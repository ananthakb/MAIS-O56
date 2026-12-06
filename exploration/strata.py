"""Which family points are special (rank J_A < 104), and m(p) = lambda_min(H on W(p) minus T_p) on each piece."""
import sys
import os; HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, "..", "certificates", "theorem-A")); sys.path.insert(0, HERE)  # margin.py from ../certificates/theorem-A; family.py, rep.py from here
import numpy as np
from scipy.linalg import null_space, orth
from margin import *
from family import *
M = Margin(mul, 10); d0 = point(); act = M.margins(d0) < 1 + 1e-9
mu0 = 1 / (9 * KAP); mu = np.where(act, mu0, 0.0)
H0 = None
def info(p):
    th = point(p[0], p[1], p[2:]); J = M.jac(th)[act]
    H = 2 * np.eye(180) - M.hess_comb(th, mu); T = tangent(p[0], p[1], p[2:])
    s = np.linalg.svd(J, compute_uv=False); rk = int((s > 1e-7).sum())
    W = null_space(J, rcond=1e-9); Tq = orth(T); Wn = orth(W - Tq @ (Tq.T @ W), rcond=1e-8)
    return rk, np.linalg.eigvalsh(Wn.T @ H @ Wn).min()
rng = np.random.default_rng(3)
tests = {
 "alpha,beta=0; t random": lambda: np.r_[0, 0, rng.uniform(0, 2*np.pi, 5)],
 "t=0; alpha,beta random": lambda: np.r_[rng.uniform(0, 2*np.pi, 2), np.zeros(5)],
 "alpha random; beta=0,t=0": lambda: np.r_[rng.uniform(0, 2*np.pi), 0, np.zeros(5)],
 "beta random; alpha=0,t=0": lambda: np.r_[0, rng.uniform(0, 2*np.pi), np.zeros(5)],
 "one t_j random, rest 0": lambda: np.r_[0, 0, rng.uniform(0, 2*np.pi), 0, 0, 0, 0],
 "all t_j equal random; a,b=0": lambda: np.r_[0, 0, np.full(5, rng.uniform(0, 2*np.pi))],
 "alpha=pi/3 multiples": lambda: np.r_[np.pi/3*rng.integers(6), np.pi/3*rng.integers(6), np.zeros(5)],
 "alpha in pi/15 Z, beta in pi/15 Z": lambda: np.r_[np.pi/15*rng.integers(30), np.pi/15*rng.integers(30), np.zeros(5)],
}
for name, gen in tests.items():
    out = [info(gen()) for _ in range(4)]
    print("%-36s" % name, " ".join("rk=%d m=%.6f" % o for o in out), flush=True)
