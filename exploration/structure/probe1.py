"""Structure probes on Khat(z) restricted to N~ (202-dim), z = (e^{i s}, e^{i t}) (s = 3 alpha, t = 3 beta)."""
import sys, os, numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "..", "certificates", "theorem-U", "find_sos"))
import build_K as B
D = B.build(c=2.0); Kc = D["Kc"]
def lam(s, t): return np.linalg.eigvalsh(B.K_eval(Kc, np.exp(1j*s), np.exp(1j*t))).min()
n = 72; th = 2*np.pi*np.arange(n)/n
L = np.array([[lam(s, t) for t in th] for s in th])
print("min %.9f max %.6f" % (L.min(), L.max()))
idx = np.argwhere(L < L.min() + 1e-9); print("argmin (s,t)/pi:", sorted({(round(th[i]/np.pi, 3), round(th[j]/np.pi, 3)) for i, j in idx}))
# symmetry z -> conj z in each variable
Ls = L[(-np.arange(n)) % n][:, (-np.arange(n)) % n]; L1 = L[(-np.arange(n)) % n]; L2 = L[:, (-np.arange(n)) % n]
print("lam(conj z1, conj z2) - lam:", np.abs(Ls - L).max(), " conj z1 only:", np.abs(L1 - L).max(), " conj z2 only:", np.abs(L2 - L).max())
# is lam a function of (cos s, cos t) and concave in each?
x = np.cos(th)
viol = 0; tot = 0
for j in range(n):
    xs = x[: n // 2 + 1]; ys = L[: n // 2 + 1, j]            # s in [0, pi] -> x decreasing from 1 to -1
    o = np.argsort(xs); xs, ys = xs[o], ys[o]
    d2 = (ys[2:] - ys[1:-1]) / (xs[2:] - xs[1:-1]) - (ys[1:-1] - ys[:-2]) / (xs[1:-1] - xs[:-2])
    viol += (d2 > 1e-7).sum(); tot += len(d2)
print("concavity in cos(s) at fixed t: violations %d / %d" % (viol, tot))
# eigenvalue multiplicities at the corner z = (1,1) and at a generic point
for z in [(1, 1), (-1, 1), (np.exp(0.7j), np.exp(1.9j))]:
    ev = np.linalg.eigvalsh(B.K_eval(Kc, *z))
    u, cnt = np.unique(np.round(ev, 7), return_counts=True)
    print("z=%s lowest eigenvalues (mult):" % (np.round(z, 2),), [(round(a, 6), int(b)) for a, b in zip(u[:8], cnt[:8])])
