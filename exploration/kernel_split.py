"""W~(phi) = ker G~(phi) cap N_d  =  ker Gbar  (+)  V(phi).  Sizes, and SOSC split."""
import sys
import os; HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, "..", "certificates", "theorem-A")); sys.path.insert(0, HERE)  # margin.py from ../certificates/theorem-A; family.py, rep.py from here
import numpy as np
from scipy.linalg import null_space, orth
src = open(__file__.replace("kernel_split.py", "aliasing.py")).read().split("n = 18")[0]
ns = {"__file__": __file__.replace("kernel_split.py", "aliasing.py")}; exec(compile(src, "al", "exec"), ns)
Gt, Nd, H = ns["Gt"], ns["Nd"], ns["H"]
Hn = Nd.T @ H @ Nd
def tl(G): return Nd.T @ G @ Nd
for label, tgen in [("stratum t=0", lambda r: np.zeros(5)), ("generic t", lambda r: r.uniform(0, 6, 5))]:
    rng = np.random.default_rng(0); n = 12
    tt = tgen(rng)
    Gs = [tl(Gt(2*np.pi*i/n, 2*np.pi*j/n, tt)) for i in range(n) for j in range(n)]
    Gbar = sum(Gs) / len(Gs)
    K0 = null_space(Gbar, rcond=1e-9)
    print(label, ": dim N=%d  rank Gbar=%d  dim ker Gbar=%d  lam_min(H on ker Gbar)=%.4f" % (
        Hn.shape[0], Hn.shape[0] - K0.shape[1], K0.shape[1], np.linalg.eigvalsh(K0.T @ Hn @ K0).min()))
    for (a, b) in [(0, 0), (0.7, 2.1), (1.9, 0.4)]:
        W = null_space(tl(Gt(a, b, tt)), rcond=1e-9)
        V = orth(W - K0 @ (K0.T @ W), rcond=1e-8)
        print("   (a,b)=(%.1f,%.1f): dim W~=%d  dim V=%d  m=lam_min(H on W~)=%.4f" % (a, b, W.shape[1], V.shape[1],
              np.linalg.eigvalsh(W.T @ Hn @ W).min()))
