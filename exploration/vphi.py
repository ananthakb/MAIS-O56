"""Spectrum of H on V(phi), coupling H(K0,V), and the H-orthogonal decomposition."""
import sys
import os; HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, "..", "certificates", "theorem-A")); sys.path.insert(0, HERE)  # margin.py from ../certificates/theorem-A; family.py, rep.py from here
import numpy as np
from scipy.linalg import null_space, orth, subspace_angles
src = open(__file__.replace("vphi.py", "aliasing.py")).read().split("n = 18")[0]
ns = {"__file__": __file__.replace("vphi.py", "aliasing.py")}; exec(compile(src, "al", "exec"), ns)
Gt, Nd, H = ns["Gt"], ns["Nd"], ns["H"]
Hn = Nd.T @ H @ Nd
def tl(G): return Nd.T @ G @ Nd
n = 12
Gbar = sum(tl(Gt(2*np.pi*i/n, 2*np.pi*j/n)) for i in range(n) for j in range(n)) / n**2
K0 = null_space(Gbar, rcond=1e-9); R0 = orth(Gbar, rcond=1e-9)      # range of Gbar (120)
print("H block structure wrt ker Gbar / range Gbar: |H_{K0,R0}| = %.2e" % np.linalg.norm(K0.T @ Hn @ R0))
print("spectrum H on K0 (unique, 4dp):", np.unique(np.round(np.linalg.eigvalsh(K0.T @ Hn @ K0), 4)))
print("spectrum H on R0 (unique, 4dp):", np.unique(np.round(np.linalg.eigvalsh(R0.T @ Hn @ R0), 4)))
Vs = []
for (a, b) in [(0, 0), (0.7, 2.1), (1.9, 0.4), (2.6, 2.6)]:
    W = null_space(tl(Gt(a, b)), rcond=1e-9)
    V = orth(W - K0 @ (K0.T @ W), rcond=1e-8); Vs.append(V)
    ev = np.linalg.eigvalsh(V.T @ Hn @ V)
    print("(a,b)=(%.1f,%.1f): H on V(phi): min %.4f max %.4f ; |H(K0,V)| = %.2e ; V inside range Gbar: %.1e" % (
        a, b, ev.min(), ev.max(), np.linalg.norm(K0.T @ Hn @ V), np.linalg.norm(V - R0 @ (R0.T @ V))))
print("principal angles V(0) vs V(other) (deg, max):", [round(np.degrees(subspace_angles(Vs[0], V)).max(), 1) for V in Vs[1:]])
