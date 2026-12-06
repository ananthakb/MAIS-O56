"""The std-only family M (10 neurons): for j = 0..4 and q in {q_j, q_j^perp},
    u = kap p_j^T rho(.) q,  v = kap q^T rho(.) r_j,  w = kap p_j^T rho(.) r_j,
p_j = e(alpha + 36 j deg), r_j = e(beta + 108 j deg), q_j = e(t_j).  {p_j r_j^T} is a regular simplex of
rank-one matrices, so f = (5/2) kap^3 chi_std(a b c^-1) exactly, for every parameter value."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "certificates", "theorem-A"))  # margin.py
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # rep.py
import numpy as np
from margin import S3
from rep import std_rep

els, mul, inv, sgn, chistd = S3()
RHO = std_rep(els)
KAP = 5.0 ** (-1 / 3)          # min margin = 5 kap^3 = 1


def e(t):
    return np.array([np.cos(t), np.sin(t)])


def point(alpha=0.0, beta=0.0, t=(0, 0, 0, 0, 0), kap=KAP):
    neurons = []
    for j in range(5):
        p = e(alpha + j * np.pi / 5); r = e(beta + 3 * j * np.pi / 5)
        for q in (e(t[j]), e(t[j] + np.pi / 2)):
            u = kap * np.einsum("i,gij,j->g", p, RHO, q)
            v = kap * np.einsum("i,gij,j->g", q, RHO, r)
            w = kap * np.einsum("i,gij,j->g", p, RHO, r)
            neurons.append(np.stack([u, v, w]))
    return np.array(neurons).ravel()


def tangent(alpha=0.0, beta=0.0, t=(0, 0, 0, 0, 0), h=1e-6):
    """Central differences of the 7-parameter map (float; the arb version is in certify_std.py)."""
    base = np.array([alpha, beta, *t], float)
    cols = []
    for k in range(7):
        dp = np.zeros(7); dp[k] = h
        a = base + dp; b = base - dp
        cols.append((point(a[0], a[1], a[2:]) - point(b[0], b[1], b[2:])) / (2 * h))
    return np.array(cols).T
