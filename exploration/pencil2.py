"""Bivariate kernel sections in z1 = e^{3i alpha}, z2 = e^{3i beta} (t = 0): x(z) = sum_{j<=M1,k<=M2} x_jk z1^j z2^k,
J~(alpha,beta) x(z) == 0.  Uses Laurent coefficients of J~ in (w1, w2) = (e^{i alpha}, e^{i beta})."""
import sys
import os; HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, "..", "certificates", "theorem-A")); sys.path.insert(0, HERE)  # margin.py from ../certificates/theorem-A; family.py, rep.py from here
import numpy as np
from scipy.linalg import null_space
src = open(__file__.replace("pencil2.py", "aliasing.py")).read().split("def Gt")[0]
ns = {"__file__": __file__.replace("pencil2.py", "aliasing.py")}; exec(compile(src, "al", "exec"), ns)
M, act, point, Lp, Nd = ns["M"], ns["act"], ns["point"], ns["Lp"], ns["Nd"]
def Jt(a, b):
    p = np.r_[a, b, np.zeros(5)]; J = M.jac(point(a, b, np.zeros(5)))[act]; J = J - J.mean(0)
    return J @ Lp(p) @ Nd
n = 12
S_ = np.array([[Jt(2*np.pi*i/n, 2*np.pi*j/n) for j in range(n)] for i in range(n)])
C = np.fft.fft2(S_, axes=(0, 1)) / n**2
def coef(f1, f2): return C[(-f1) % n, (-f2) % n]                  # J~ = sum coef(f1,f2) w1^f1 w2^f2
sup = [(f1, f2) for f1 in range(-5, 6) for f2 in range(-5, 6) if np.linalg.norm(coef(f1, f2)) > 1e-9]
print("bivariate support size", len(sup), " max |f1|,|f2|:", max(abs(a) for a, b in sup), max(abs(b) for a, b in sup))
# check reconstruction
a0, b0 = 0.41, 1.77
rec = sum(coef(f1, f2) * np.exp(1j * (f1 * a0 + f2 * b0)) for f1, f2 in sup)
print("reconstruction error:", np.abs(rec - Jt(a0, b0)).max())
def sections(powers):
    """x(w) = sum_{(e1,e2) in powers} x_e w1^e1 w2^e2 ; require coefficient of every monomial of J~ x to vanish"""
    out = {}
    for (f1, f2) in sup:
        for idx, (e1, e2) in enumerate(powers):
            out.setdefault((f1 + e1, f2 + e2), {})[idx] = coef(f1, f2)
    A = np.vstack([np.hstack([blk.get(i, np.zeros((108, 172))) for i in range(len(powers))]) for blk in out.values()])
    return null_space(A, rcond=1e-9).shape[1]
print("alpha only, powers {0,3}:", sections([(0, 0), (3, 0)]), " (expect 2*56+16 = 128 if sections are polys in z1)")
print("alpha only, powers {0,3,6}:", sections([(0, 0), (3, 0), (6, 0)]), " (expect 3*56+2*16+2 = 202)")
for M1 in range(0, 2):
    for M2 in range(0, 2):
        pw = [(3*j, 3*k) for j in range(M1 + 1) for k in range(M2 + 1)]
        print("bidegree <= (%d,%d) in (z1,z2): dim sections = %d" % (M1, M2, sections(pw)), flush=True)
