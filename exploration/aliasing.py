"""Aliasing test on the stratum t = 0: Gt(a,b) = L_p^T G(p) L_p on N_d, Fourier modes in (alpha, beta);
G_low = Gbar - sum_k (|E_k| + |E_k^*|); is H + c G_low > 0 on N_d for some c?"""
import sys
import os; HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, "..", "certificates", "theorem-A")); sys.path.insert(0, HERE)  # margin.py from ../certificates/theorem-A; family.py, rep.py from here
import numpy as np
from scipy.linalg import null_space, sqrtm
src = open(__file__.replace("aliasing.py", "inclusion_test.py")).read().split("Wd = null_space")[0]
ns = {"__file__": __file__}; exec(compile(src, "inc", "exec"), ns)
M, act, point, Lp, tangent, KAP = ns["M"], ns["act"], ns["point"], ns["Lp"], ns["tangent"], ns["KAP"]
mu0 = 1 / (9 * KAP); mu = np.where(act, mu0, 0.0)
d0 = point(); H = 2 * np.eye(180) - M.hess_comb(d0, mu)
Nd = null_space(np.vstack([d0[None, :], tangent().T]))          # 180 x 172
def Gt(a, b, t=np.zeros(5)):
    p = np.r_[a, b, t]; th = point(a, b, t); J = M.jac(th)[act]; Jc = J - J.mean(0)
    L = Lp(p); return L.T @ (mu0 * Jc.T @ Jc) @ L
n = 18
grid = np.array([[Nd.T @ Gt(2*np.pi*i/n, 2*np.pi*j/n) @ Nd for j in range(n)] for i in range(n)])
F = np.fft.fft2(grid, axes=(0, 1)) / n**2
norms = np.linalg.norm(F, axis=(2, 3))
sup = [(i if i <= n//2 else i - n, j if j <= n//2 else j - n, norms[i, j]) for i in range(n) for j in range(n) if norms[i, j] > 1e-9]
print("Fourier support (m, n, |coef|):", [(a, b, round(c, 3)) for a, b, c in sorted(sup)])
Gbar = F[0, 0].real
def absm(A): return sqrtm(A.conj().T @ A).real
Glow = Gbar.copy(); seen = set()
for a, b, c in sup:
    if (a, b) == (0, 0) or (-a, -b) in seen: continue
    seen.add((a, b)); Ek = F[a % n, b % n]
    Glow -= absm(Ek) + absm(Ek.conj().T)
Hn = Nd.T @ H @ Nd
for c in [10, 30, 100, 300, 1000, 1e4]:
    print("c=%6g  lam_min(H + c Gbar)=%.4f   lam_min(H + c G_low)=%.4f" % (c, np.linalg.eigvalsh(Hn + c * Gbar).min(), np.linalg.eigvalsh(Hn + c * Glow).min()))
mins = [np.linalg.eigvalsh(Hn + 200 * mu0 * 0 + 200 * grid[i, j]).min() for i in range(n) for j in range(n)]
print("check: min over grid of lam_min(H + 200 Gt) = %.4f" % min(mins))
