"""Audit of the integration and of the finishing step, on a subset of seeds of one grid cell.
Run: python3 -I audit_integration.py m tau lam seed_lo seed_hi > results/audit_m{m}_tau{tau}_lam{lam}.txt
For each seed, compared with the grid record (results/cell_*.jsonl, RK45 rtol 1e-8 + L-BFGS finish):
  (A) DOP853 with rtol 1e-11, atol 1e-13, same chunk/finish/acceptance protocol as run_cell.py;
  (B) RK45 (grid tolerances) flow alone, no finish, to t = 1600/lam: the 'pure flow' endpoint;
  (C) L-BFGS finish of (B): a longer flow followed by the same finish.
Reported: b_sgn, b_std, n_live and L for grid / A / B / C."""
import sys, os, json, time
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import numpy as np
from multiprocessing import Pool
from scipy.integrate import solve_ivp
from scipy.optimize import minimize
from s3model import Model, class_weights
import run_cell as RC


def flow(M, x, t, T, method, rtol, atol):
    s = solve_ivp(lambda _t, y: -M.grad(y), (t, T), x, method=method, rtol=rtol, atol=atol)
    return s.y[:, -1]


def finish(M, x):
    return minimize(lambda q: M.loss_grad(q), x, jac=True, method="L-BFGS-B",
                    options=dict(gtol=1e-12, ftol=1e-16, maxiter=20000, maxcor=30)).x


def job(args):
    m, tau, lam, seed = args
    M = Model(m, lam)
    x0 = tau * np.random.default_rng([8056, m, seed]).normal(size=18 * m)
    out = {"seed": seed}
    t0 = time.time()
    # (A) tight DOP853, same protocol
    x, t = x0.copy(), 0.0
    for K in RC.KS:
        x = flow(M, x, t, K / lam, "DOP853", 1e-11, 1e-13); t = K / lam
        if np.linalg.norm(x) < 1e-4:
            out["A"] = ("died", K); break
        fo, _ = RC.observe(M, x); xf = finish(M, x); fi, _ = RC.observe(M, xf)
        if (np.linalg.norm(xf - x) / np.linalg.norm(x) < 1e-2 and abs(fi["b_sgn"] - fo["b_sgn"]) < 1e-3
                and abs(fi["b_std"] - fo["b_std"]) < 1e-3 and fi["n_live"] == fo["n_live"]) or K == 800:
            out["A"] = (fi["b_sgn"], fi["b_std"], fi["n_live"], fi["L"], K); break
    # (B) long pure flow
    x = flow(M, x0, 0.0, 1600 / lam, "RK45", 1e-8, 1e-10)
    if np.linalg.norm(x) < 1e-4:
        out["B"] = out["C"] = ("died",)
    else:
        fo, _ = RC.observe(M, x); out["B"] = (fo["b_sgn"], fo["b_std"], fo["n_live"], fo["L"], fo["grad"])
        fi, _ = RC.observe(M, finish(M, x)); out["C"] = (fi["b_sgn"], fi["b_std"], fi["n_live"], fi["L"], fi["grad"])
    out["runtime_s"] = time.time() - t0
    return out


if __name__ == "__main__":
    m, tau, lam, lo, hi = int(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
    grid = {}
    fn = os.path.join(here, "results", f"cell_m{m}_tau{tau:g}_lam{lam:g}.jsonl")
    for l in open(fn):
        r = json.loads(l); grid[r["seed"]] = r
    with Pool(4) as P:
        res = P.map(job, [(m, tau, lam, s) for s in range(lo, hi)])
    print(f"# audit m={m} tau={tau:g} lam={lam:g} seeds {lo}..{hi-1}")
    print("# seed | grid (b_sgn, b_std, n_live, L) | A: DOP853 tight + finish | B: RK45 flow to 1600/lam (|grad|) | C: finish of B")
    dA, dB, dC = [], [], []
    for o in res:
        g = grid[o["seed"]]
        if g["status"] == "died":
            print(o["seed"], "grid died;", o); continue
        G = (g["finish"]["b_sgn"], g["finish"]["b_std"], g["finish"]["n_live"], g["finish"]["L"])
        f = lambda v: "died" if v[0] == "died" else f"({v[0]:.5f}, {v[1]:.5f}, {v[2]}, {v[3]:.7f})"
        print(f"{o['seed']} | {f(G)} K={g['K']} | {f(o['A'])} K={o['A'][-1]} | {f(o['B'])} {o['B'][-1]:.1e} | {f(o['C'])} | {o['runtime_s']:.0f}s")
        for d, k in ((dA, "A"), (dB, "B"), (dC, "C")):
            if o[k][0] != "died":
                d.append(max(abs(o[k][0] - G[0]), abs(o[k][1] - G[1])))
    for nm, d in (("A", dA), ("B", dB), ("C", dC)):
        if d:
            print(f"max |db| grid vs {nm}: {max(d):.2e}; #>1e-3: {sum(x > 1e-3 for x in d)}/{len(d)}")
