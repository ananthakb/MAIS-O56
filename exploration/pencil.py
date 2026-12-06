"""c2: kernel bundle of the constraint Jacobian as a polynomial pencil in w = e^{i alpha} (beta fixed, t = 0).
J~(alpha) = L^T J(Phi) L restricted to N_d (rows: 108 active margins, centred). Laurent support in w; then
dimension of polynomial kernel sections of degree <= M  ->  Kronecker minimal indices."""
import sys
import os; HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, "..", "certificates", "theorem-A")); sys.path.insert(0, HERE)  # margin.py from ../certificates/theorem-A; family.py, rep.py from here
import numpy as np
from scipy.linalg import null_space
src = open(__file__.replace("pencil.py", "aliasing.py")).read().split("def Gt")[0]
ns = {"__file__": __file__.replace("pencil.py", "aliasing.py")}; exec(compile(src, "al", "exec"), ns)
M, act, point, Lp, Nd = ns["M"], ns["act"], ns["point"], ns["Lp"], ns["Nd"]
def Jt(a, b):
    p = np.r_[a, b, np.zeros(5)]; J = M.jac(point(a, b, np.zeros(5)))[act]; J = J - J.mean(0)
    return J @ Lp(p) @ Nd                                       # 108 x 172
b0 = 0.83; n = 16
S_ = np.array([Jt(2*np.pi*k/n, b0) for k in range(n)])
C = np.fft.fft(S_, axis=0) / n                                  # coefficient of e^{-i m alpha}? numpy: sum x_k e^{-2pi i k m/n}
freqs = [m if m <= n//2 else m - n for m in range(n)]
sup = sorted([(-f, np.linalg.norm(C[m])) for m, f in zip(range(n), freqs) if np.linalg.norm(C[m]) > 1e-9])
print("alpha-frequency support of J~ (freq, norm):", [(f, round(v, 3)) for f, v in sup])
fs = [f for f, _ in sup]; fmin, fmax = min(fs), max(fs)
coef = {f: C[(-f) % n] for f in fs}                             # J~(alpha) = sum_f coef[f] e^{i f alpha}
deg = fmax - fmin
# polynomial P(w) = w^{-fmin} J~ = sum_{k=0}^{deg} P_k w^k, P_k = coef[fmin+k]
P = [coef.get(fmin + k, np.zeros((108, 172))) for k in range(deg + 1)]
for Mdeg in range(0, 7):
    # x(w) = sum_{j=0}^{Mdeg} x_j w^j ; P(w) x(w) = sum_l (sum_{k+j=l} P_k x_j) w^l = 0
    rows = []
    for l in range(deg + Mdeg + 1):
        rows.append(np.hstack([P[l - j] if 0 <= l - j <= deg else np.zeros((108, 172)) for j in range(Mdeg + 1)]))
    A = np.vstack(rows)
    dimS = null_space(A, rcond=1e-9).shape[1]
    print("M=%d: dim of degree-<=M kernel sections = %d" % (Mdeg, dimS), flush=True)
print("generic kernel rank (should be 74):", null_space(Jt(0.37, b0), rcond=1e-9).shape[1])
