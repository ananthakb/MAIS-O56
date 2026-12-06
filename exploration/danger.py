"""Danger space D = span of eigenvectors of H with eigenvalue <= 0 (per neuron: radial -2, rotations 0).
Exact Schur reduction of SOSC to D:  for y in D, cost(y) = min { z^T H z : z in P, J(y+z)=0 } , gain = y^T H y.
SOSC on W  <=>  cost(y) + y^T H y > 0 for y in D minus (T, d) with J y in range(J_P) (+ trivial P-part)."""
import sys
import os; HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, "..", "certificates", "theorem-A")); sys.path.insert(0, HERE)  # margin.py from ../certificates/theorem-A; family.py, rep.py from here
import numpy as np
from scipy.linalg import null_space, orth
from margin import *
from family import *
M = Margin(mul, 10); d0 = point(); act = M.margins(d0) < 1 + 1e-9
mu0 = 1 / (9 * KAP); mu = np.where(act, mu0, 0.0)
def analyse(p):
    th = point(p[0], p[1], p[2:]); J = M.jac(th)[act]
    H = 2 * np.eye(180) - M.hess_comb(th, mu); T = tangent(p[0], p[1], p[2:])
    w, V = np.linalg.eigh(H)
    D = V[:, w < 1]; P = V[:, w >= 1]; HP = np.diag(w[w >= 1])
    rad = V[:, w < -1]
    JD, JP = J @ D, J @ P
    # minimal H-cost compensation: z = P c, minimise c^T HP c s.t. JP c = -JD y  -> cost = (JD y)^T (JP HP^-1 JP^T)^+ (JD y)
    Sm = JP @ np.diag(1 / w[w >= 1]) @ JP.T
    Sp = np.linalg.pinv(Sm, rcond=1e-10)
    # feasibility: JD y in range(JP)
    Rng = orth(JP, rcond=1e-9); Rp = np.eye(108) - Rng @ Rng.T
    Y = null_space(Rp @ JD, rcond=1e-9)                  # y-coefficients (in D basis) feasible
    # remove family tangent and radial d (expressed in D coordinates)
    TD = D.T @ np.c_[T, th]                               # T and d lie in D (check residual)
    resid = np.linalg.norm(np.c_[T, th] - D @ TD)
    Q = orth(Y - orth(TD) @ (orth(TD).T @ Y), rcond=1e-8)
    S = JD.T @ Sp @ JD + np.diag(w[w < 1])                # reduced form on D coordinates
    ev, U = np.linalg.eigh(Q.T @ S @ Q)
    y = Q @ U[:, 0]; radial_weight = np.linalg.norm((D.T @ rad) @ (rad.T @ D) @ y) ** 2
    return D.shape[1], resid, Q.shape[1], ev[0], radial_weight
rng = np.random.default_rng(11)
for p in [np.zeros(7)] + [np.r_[rng.uniform(0, 6, 2), np.zeros(5)] for _ in range(3)] + [rng.uniform(0, 6, 7) for _ in range(2)]:
    dD, res, dQ, m, rw = analyse(p)
    print("p=%s dimD=%d (T,d in D: resid %.1e) feasible dim=%d  min reduced=%.6f  radial share of minimiser=%.3f" % (np.round(p[:3], 2), dD, res, dQ, m, rw))
