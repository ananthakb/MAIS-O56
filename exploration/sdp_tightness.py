"""Tightness of the bidegree-(1,1) Gram SDP at eps0 = 0.2 (float; untrusted; not part of any proof).
Written during the curation of this folder, to reproduce two numbers of the original SOS search (that folder was not copied; see certificates/theorem-U/find_sos/README.md and exploration/README.md, "What was not copied"):
  (a) the optimum t* of the Gram SDP for the reduced polynomial S_eps0(z) (Clarabel), and
  (b) the minimum of lambda_min(S_eps0(z)) on an n x n grid of the torus.
It imports the search code of ../certificates/theorem-U/find_sos (build_K, reduce, sos_sdp) but writes nothing there:
the coefficients are built in memory (build_K.build) instead of being read from find_sos/coeffs.npz, and no Gram matrix
is saved.  Usage: python3 sdp_tightness.py [eps0=0.2] [grid n=96] [solver=CLARABEL]   (Clarabel: about 7 min)"""
import os, sys, time
os.environ.setdefault("OMP_NUM_THREADS", "2"); os.environ.setdefault("OPENBLAS_NUM_THREADS", "2")
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "certificates", "theorem-U", "find_sos"))
import numpy as np
import build_K as B
import reduce as RD
import sos_sdp as SS

eps0 = float(sys.argv[1]) if len(sys.argv) > 1 else 0.2
ng = int(sys.argv[2]) if len(sys.argv) > 2 else 96
solver = sys.argv[3] if len(sys.argv) > 3 else "CLARABEL"

t0 = time.time()
D = B.build(c=2.0); Kc, Nb = D["Kc"], D["Nb"]
V, Wc, _ = RD.schur_split(Kc)
Sc, Bm, Dm = RD.reduced(Kc, eps0, V, Wc)
print(f"built K and the Schur reduction in {time.time() - t0:.0f}s: dim V = {V.shape[1]}, dim W = {Wc.shape[1]}, "
      f"lambda_min(D) = {np.linalg.eigvalsh(Dm).min():.4f}")

# (b) grid minimum of lambda_min(S(z)), S(z) = sum_{m,n} Sc[m+1,n+1] z1^m z2^n
th = 2 * np.pi * np.arange(ng) / ng
lm = np.array([[np.linalg.eigvalsh(B.K_eval(Sc, np.exp(1j * s), np.exp(1j * t))).min() for t in th] for s in th])
i, j = np.unravel_index(lm.argmin(), lm.shape)
print(f"eps0 = {eps0}: min over {ng}x{ng} grid of lambda_min(S(z)) = {lm.min():.7f} at (3alpha, 3beta)/pi = "
      f"({th[i] / np.pi:.4f}, {th[j] / np.pi:.4f})", flush=True)

# (a) the Gram SDP, same setup as sos_sdp.setup but with the in-memory coefficients
Ub, ch = RD.sym_basis(V, Nb)
C, leak = RD.to_sym(Sc, Ub, ch)
d = len(ch); Mon = [(a, b) for a in range(2) for b in range(2)]
blocks = {c: [] for c in range(10)}
for qi, q in enumerate(Mon):
    for k in range(d):
        blocks[(ch[k] + SS.charge(q)) % 10].append((qi, k))
P = dict(Kc=Kc, Nb=Nb, V=V, Wc=Wc, Sc=Sc, B=Bm, Dm=Dm, Ub=Ub, ch=ch, C=C, d=d, M=Mon, blocks=blocks, eps0=eps0)
print(f"Gram blocks {[len(r) for r in blocks.values()]}, charge leak {leak:.1e}", flush=True)
prob, Xv, t, _, tt = SS.solve(P, "maxt", 0.0, solver)
print(f"solver {solver}: status {prob.status}, t* = {t:.7f}, time {tt:.0f}s, "
      f"max abs residual {SS.residual(P, Xv, t):.1e}")
print(f"|grid min - t*| = {abs(lm.min() - t):.1e}")
