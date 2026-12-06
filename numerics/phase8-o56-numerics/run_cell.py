"""O56 numerics: gradient flow of the exact MAIS-A5 S3 x^2 loss, then a local finish (evidence only).

Run:  python3 -I run_cell.py m tau lam seed_lo seed_hi [workers] [Kmax]
      e.g. python3 -I run_cell.py 100 1 1e-3 0 50 4
Writes results/cell_m{m}_tau{tau}_lam{lam}.jsonl (one JSON record per seed; existing seeds are skipped;
the field _live_params holds the live-neuron parameters of the finished endpoint, 18 numbers per neuron).

Initialization: theta(0) = tau * Z, Z = numpy default_rng([8056, m, seed]).normal(size=18 m).  The same Z is
used for every (tau, lam): common random numbers across the lambda and tau axes.

Per seed:
 1. Flow  theta' = -grad L_lam  with scipy RK45 (rtol 1e-8, atol 1e-10), in chunks ending at t = K/lam,
    K in KS (cumulative).  If ||theta|| < 1e-4 at a chunk end: 'died' (theta -> 0; the origin is a strict
    local minimum of L_lam for every lam > 0).
 2. After each chunk with K >= 20: L-BFGS finish (gtol 1e-12) from the flow point.  The finish is accepted
    ('resolved') when it stays in the same basin: relative move ||dtheta||/||theta|| < 1e-2,
    |db_sgn|, |db_std| < 1e-3 and the same live-neuron count.  Otherwise the flow continues.
    If K reaches Kmax without acceptance the run is 'unresolved' and both endpoints are recorded.
 3. Observables at the flow end and at the finish (see README).
"""
import sys, os, json, time
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import numpy as np
from multiprocessing import Pool
from scipy.integrate import solve_ivp
from scipy.optimize import minimize
from s3model import Model, class_weights, neuron_stats, margin

KS = [20, 50, 100, 200, 400, 800, 1600]
LIVE_REL = 1e-3      # live neuron: ||theta_i|| > LIVE_REL * max_j ||theta_j||
PURE_DELTA = 0.05    # (delta, rho)-purity threshold for the per-neuron classification


def observe(M, x):
    m = M.m
    f = M.logits(x)
    L, g = M.loss_grad(x)
    nrm = float(np.linalg.norm(x))
    norms, E, fs, ft = neuron_stats(x, m)
    live = norms > LIVE_REL * norms.max() if norms.max() > 0 else np.zeros(m, bool)
    bs, bt = class_weights(f)
    kinds = ["sgn" if fs[i] >= 1 - PURE_DELTA else "std" if ft[i] >= 1 - PURE_DELTA else "mixed"
             for i in np.where(live)[0]]
    return dict(L=float(L), ce=float(M.ce(x)), norm=nrm, grad=float(np.linalg.norm(g)),
                b_sgn=float(bs), b_std=float(bt),
                gamma=float(margin(f) / nrm ** 3) if nrm > 0 else float("nan"),
                n_live=int(live.sum()), n_sgn=kinds.count("sgn"), n_std=kinds.count("std"),
                n_mixed=kinds.count("mixed"),
                live_sgn_frac=[float(fs[i]) for i in np.where(live)[0]],
                live_norms=[float(norms[i]) for i in np.where(live)[0]],
                max_dead_norm=float(norms[~live].max()) if (~live).any() else 0.0), live


def live_hess_min(lam, x, live):
    """Smallest eigenvalue of the Hessian restricted to the live neurons.  (At a dead neuron theta_i = 0 the
    Hessian block is exactly 2 lam I and decoupled; near it, approximately so.)"""
    xl = x.reshape(-1, 18)[live].ravel()
    Ml = Model(int(live.sum()), lam)
    n = xl.size
    H = np.array([Ml.hessp(xl, e) for e in np.eye(n)])
    H = (H + H.T) / 2
    ev = np.linalg.eigvalsh(H)
    return float(ev[0]), float(ev[min(1, n - 1)])


def run(args):
    m, tau, lam, seed, Kmax = args
    M = Model(m, lam)
    z = np.random.default_rng([8056, m, seed]).normal(size=18 * m)
    x = tau * z
    t, t0, nfev = 0.0, time.time(), 0
    rec = dict(m=m, tau=tau, lam=lam, seed=seed, init="tau*default_rng([8056,m,seed]).normal(18m)")
    status, fin, xf = "unresolved", None, None
    for K in [k for k in KS if k <= Kmax]:
        T = K / lam
        s = solve_ivp(lambda _t, y: -M.grad(y), (t, T), x, method="RK45", rtol=1e-8, atol=1e-10)
        nfev += s.nfev
        if s.status != 0:
            status = "solver-fail"; break
        x, t = s.y[:, -1], T
        if np.linalg.norm(x) < 1e-4:
            status = "died"; break
        flow, live = observe(M, x)
        r = minimize(lambda q: M.loss_grad(q), x, jac=True, method="L-BFGS-B",
                     options=dict(gtol=1e-12, ftol=1e-16, maxiter=20000, maxcor=30))
        fin, livef = observe(M, r.x)
        move = float(np.linalg.norm(r.x - x) / np.linalg.norm(x))
        ok = (move < 1e-2 and abs(fin["b_sgn"] - flow["b_sgn"]) < 1e-3 and abs(fin["b_std"] - flow["b_std"]) < 1e-3
              and fin["n_live"] == flow["n_live"] and np.linalg.norm(r.x) > 1e-4)
        xf = r.x
        rec.update(K=K, T=T, flow=flow, finish=fin, finish_move=move, finish_nit=int(r.nit))
        if ok:
            status = "resolved"; break
    rec["status"] = status
    rec["nfev"] = nfev
    if status == "died":
        rec.update(K=K, T=t, flow=dict(norm=float(np.linalg.norm(x)), b_sgn=0.0, b_std=0.0, n_live=0), finish=None)
    if xf is not None and status != "died":
        live = np.array(neuron_stats(xf, m)[0] > LIVE_REL * neuron_stats(xf, m)[0].max())
        rec["hess_min_live"], rec["hess_2nd_live"] = live_hess_min(lam, xf, live)
        rec["_live_params"] = xf.reshape(m, 18)[live].tolist()
    rec["runtime_s"] = time.time() - t0
    return rec


if __name__ == "__main__":
    m, tau, lam = int(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3])
    lo, hi = int(sys.argv[4]), int(sys.argv[5])
    W = int(sys.argv[6]) if len(sys.argv) > 6 else 4
    Kmax = float(sys.argv[7]) if len(sys.argv) > 7 else 800
    os.makedirs(os.path.join(here, "results"), exist_ok=True)
    out = os.path.join(here, "results", f"cell_m{m}_tau{tau:g}_lam{lam:g}.jsonl")
    done = set()
    if os.path.exists(out):
        done = {json.loads(l)["seed"] for l in open(out)}
    todo = [(m, tau, lam, sd, Kmax) for sd in range(lo, hi) if sd not in done]
    t0 = time.time()
    with Pool(W) as P, open(out, "a") as fh:
        for rec in P.imap_unordered(run, todo):
            fh.write(json.dumps(rec) + "\n"); fh.flush()
    print(f"cell m={m} tau={tau:g} lam={lam:g}: {len(todo)} runs in {time.time() - t0:.0f}s", flush=True)
