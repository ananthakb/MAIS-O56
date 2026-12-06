"""Singular values of the active-gradient matrix at theta_star = Phi(0) (LICQ check, float).
Written during the curation of this folder (no earlier script printed these singular values).
Rows: the gradients of the active margins q_k (uncentred), k in A, |A| = 108."""
import sys
import os; HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, "..", "certificates", "theorem-A")); sys.path.insert(0, HERE)  # margin.py from ../certificates/theorem-A; family.py, rep.py from here
import numpy as np
from margin import *
from family import *
M = Margin(mul, 10); d0 = point(); act = M.margins(d0) < 1 + 1e-9
J = M.jac(d0)[act]
s = np.linalg.svd(J, compute_uv=False)                     # descending
print("active constraints: %d of %d; J_A is %d x %d" % (act.sum(), act.size, *J.shape))
print("rank (singular values > 1e-7): %d" % (s > 1e-7).sum())
print("smallest 12 singular values (ascending):", " ".join("%.3e" % x for x in s[::-1][:12]))
k = int((s <= 1e-7).sum())
print("%d singular values <= 1e-7, the largest of them %.2e; next singular value %.4f" % (k, s[::-1][k - 1], s[::-1][k]))
