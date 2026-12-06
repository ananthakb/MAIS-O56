"""Test: is L_p^T W(p) contained in W(d)?  (W = ker J_A, L_p the torus action.)"""
import sys
import os; HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, "..", "certificates", "theorem-A")); sys.path.insert(0, HERE)  # margin.py from ../certificates/theorem-A; family.py, rep.py from here
import numpy as np
from scipy.linalg import null_space
from margin import *
from family import *
M = Margin(mul, 10); d0 = point(); act = M.margins(d0) < 1 + 1e-9
RH = np.array(RHO)                      # (6,2,2)
def R(x): return np.array([[np.cos(x), -np.sin(x)], [np.sin(x), np.cos(x)]])
# std projection: u -> A = (1/3) sum_a u(a) rho(a);  back: u_std(a) = <A, rho(a)>
P = np.einsum("aij->aij", RH).reshape(6, 4)          # rows: rho(a) flattened
def neuron_map(Ra, Rb):
    """18x18 map on (u,v,w) for one neuron given left/right rotations per slot:
    slot k: X -> Ra[k] X Rb[k]^T on std part, identity on trivial+sign part."""
    blocks = []
    for k in range(3):
        Mk = np.kron(Ra[k], Rb[k])                   # vec(Ra X Rb^T) = (Ra kron Rb) vec(X) (row-major)
        to_A = P.T / 3.0                              # 4x6
        std_proj = P @ to_A                           # 6x6 projector onto std
        blocks.append(np.eye(6) - std_proj + P @ Mk @ to_A)
    out = np.zeros((18, 18))
    for k in range(3): out[6*k:6*k+6, 6*k:6*k+6] = blocks[k]
    return out
def Lp(p):
    al, be, t = p[0], p[1], p[2:]
    L = np.zeros((180, 180)); n = 0
    for j in range(5):
        for _ in range(2):
            Ra = [R(al), R(t[j]), R(al)]; Rb = [R(t[j]), R(be), R(be)]
            L[18*n:18*n+18, 18*n:18*n+18] = neuron_map(Ra, Rb); n += 1
    return L
Wd = null_space(M.jac(d0)[act], rcond=1e-9)
rng = np.random.default_rng(2)
for _ in range(5):
    p = rng.uniform(0, 2*np.pi, 7); L = Lp(p)
    th = point(p[0], p[1], p[2:])
    print("check L_p d = Phi(p):", np.abs(L @ d0 - th).max(), " orthogonal:", np.abs(L.T @ L - np.eye(180)).max())
    Wp = null_space(M.jac(th)[act], rcond=1e-9)
    Y = L.T @ Wp
    res = Y - Wd @ (Wd.T @ Y)
    print("  dim W(p)=%d  residual of L_p^T W(p) outside W(d): %.2e" % (Wp.shape[1], np.linalg.norm(res)))
