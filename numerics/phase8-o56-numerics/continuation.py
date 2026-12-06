"""Supplementary (not gradient flow from initialization): follow grid endpoints at lam0 along the local-minimum
branch as lam -> 0, to see whether b_sgn of a fixed basin family converges to a positive limit or drifts to 0.
For each lam_k in a geometric ladder below lam0: warm start from the previous minimum (live neurons only,
dead neurons dropped, scaled by (log(1/lam_k)/log(1/lam_{k-1}))^(1/3), the leading-order growth of ||theta||),
short gradient flow (RK45, t = 20/lam_k, to stay in the basin) then L-BFGS finish (gtol 1e-12 relative to scale).
Run: python3 -I continuation.py m tau lam0 seed_lo seed_hi > results/continuation_m{m}_tau{tau}_lam{lam0}.txt"""
import sys, os, json
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import numpy as np
from multiprocessing import Pool
from scipy.integrate import solve_ivp
from scipy.optimize import minimize
from s3model import Model, class_weights, neuron_stats, margin

LADDER = [1e-5, 1e-6, 1e-7, 1e-8, 1e-10, 1e-12]


def job(args):
    rec, lam0 = args
    x = np.array(rec["_live_params"]).ravel()
    m = x.size // 18
    lam_prev = lam0
    out = []
    for lam in LADDER:
        M = Model(m, lam)
        x = x * (np.log(1 / lam) / np.log(1 / lam_prev)) ** (1 / 3)
        s = solve_ivp(lambda _t, y: -M.grad(y), (0, 20 / lam), x, method="RK45", rtol=1e-9, atol=1e-12,
                      t_eval=[20 / lam])  # store only the end point (memory)
        y = s.y[:, -1]
        r = minimize(lambda q: M.loss_grad(q), y, jac=True, method="L-BFGS-B",
                     options=dict(gtol=1e-13, ftol=1e-18, maxiter=50000, maxcor=30))
        bf = class_weights(M.logits(y)); x = r.x
        f = M.logits(x); bs, bt = class_weights(f)
        nr, E, fs, _ = neuron_stats(x, m)
        live = nr > 1e-3 * nr.max()
        g = np.linalg.norm(M.grad(x))
        out.append((lam, bs, bt, int(live.sum()), int((fs[live] >= .9).sum()), int((fs[live] <= .1).sum()),
                    float(np.linalg.norm(x)), float(margin(f) / np.linalg.norm(x) ** 3), float(g),
                    max(abs(bf[0] - bs), abs(bf[1] - bt))))
        lam_prev = lam
    return rec["seed"], rec["finish"]["b_sgn"], rec["finish"]["b_std"], out


if __name__ == "__main__":
    m, tau, lam0, lo, hi = int(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
    fn = os.path.join(here, "results", f"cell_m{m}_tau{tau:g}_lam{lam0:g}.jsonl")
    recs = sorted([json.loads(l) for l in open(fn)], key=lambda r: r["seed"])
    recs = [r for r in recs if lo <= r["seed"] < hi and r["status"] != "died"]
    with Pool(4) as P:
        res = P.map(job, [(r, lam0) for r in recs])
    print(f"# continuation from m={m} tau={tau:g} lam0={lam0:g}; columns: lam b_sgn b_std n_live n_sgn n_std "
          f"|theta| gamma |grad| |db(flow vs finish)|")
    for seed, bs0, bt0, out in res:
        print(f"seed {seed}: lam0 b=({bs0:.4f},{bt0:.4f})")
        for o in out:
            print("   %.0e %.5f %.5f %d %d %d %.4f %.5e %.1e %.1e" % o)
