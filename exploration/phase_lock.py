"""Are the Fourier coefficients of G~(alpha,beta) phase-locked so that G~ depends only on cos3a, cos3b (and cos3a cos3b)?"""
import sys
import os; HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, "..", "certificates", "theorem-A")); sys.path.insert(0, HERE)  # margin.py from ../certificates/theorem-A; family.py, rep.py from here
import numpy as np
src = open(__file__.replace("phase_lock.py", "aliasing.py")).read().split("n = 18")[0]
ns = {"__file__": __file__.replace("phase_lock.py", "aliasing.py")}; exec(compile(src, "al", "exec"), ns)
Gt, Nd = ns["Gt"], ns["Nd"]
n = 6
grid = np.array([[Nd.T @ Gt(2*np.pi*i/(3*n), 2*np.pi*j/(3*n)) @ Nd for j in range(n)] for i in range(n)])   # period 2pi/3
F = np.fft.fft2(grid, axes=(0, 1)) / n**2          # index k <-> frequency 3k
def c(m1, m2): return F[(-m1) % n, (-m2) % n]       # coefficient of e^{i 3(m1 a + m2 b)}
for (m1, m2) in [(1, 0), (0, 1), (1, 1), (1, -1)]:
    A = c(m1, m2)
    print("mode (%d,%d): |A|=%.3f  |Im A|=%.2e  |A - A^T|=%.2e" % (m1, m2, np.linalg.norm(A), np.linalg.norm(A.imag), np.linalg.norm(A - A.T)))
print("|c(1,1) - c(1,-1)| = %.2e  (equal => only cos3a*cos3b mixed term)" % np.linalg.norm(c(1, 1) - c(1, -1)))
print("evenness: |G(a,b) - G(-a,-b)| = %.2e, |G(a,b) - G(-a,b)| = %.2e" % (
    np.linalg.norm(Nd.T @ (Gt(0.3, 0.7) - Gt(-0.3, -0.7)) @ Nd), np.linalg.norm(Nd.T @ (Gt(0.3, 0.7) - Gt(-0.3, 0.7)) @ Nd)))

print("--- phases ---")
def best_phase(A):
    ps = np.linspace(0, np.pi, 3601); r = [np.linalg.norm((np.exp(-1j*p)*A).imag) for p in ps]
    k = int(np.argmin(r)); return ps[k], r[k]
ph = {}
for m in [(1, 0), (0, 1), (1, 1), (1, -1)]:
    ph[m] = best_phase(c(*m)); print(m, "phase %.4f (deg %.2f), residual imag %.2e" % (ph[m][0], np.degrees(ph[m][0]), ph[m][1]))
pa, pb = ph[(1, 0)][0], ph[(0, 1)][0]
print("consistency mod pi: (1,1) - (pa+pb) = %.4f ; (1,-1) - (pa-pb) = %.4f" % (((ph[(1,1)][0] - pa - pb) % np.pi), ((ph[(1,-1)][0] - pa + pb) % np.pi)))
# shift origin: alpha' = alpha + pa/3 etc. Then coefficients real; check whether sin*sin term vanishes: c'(1,1) == c'(1,-1)
A11 = np.exp(-1j*(pa + pb)) * c(1, 1); A1m = np.exp(-1j*(pa - pb)) * c(1, -1)
print("after shift: |Im A11|=%.2e |Im A1-1|=%.2e  |A11 - A1-1|=%.2e  |A11|=%.3f" % (np.linalg.norm(A11.imag), np.linalg.norm(A1m.imag), np.linalg.norm(A11 - A1m), np.linalg.norm(A11)))

print("--- ranks of oscillating modes ---")
for m in [(1, 0), (0, 1), (1, 1), (1, -1)]:
    s = np.linalg.svd(c(*m), compute_uv=False)
    print(m, "rank %d ; top singular values %s" % ((s > 1e-8).sum(), np.round(s[:8], 4)))
s0 = np.linalg.svd(c(0, 0), compute_uv=False); print("(0,0) rank", (s0 > 1e-8).sum())
