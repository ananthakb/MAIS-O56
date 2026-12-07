"""ALTERNATIVE (vertex-grid) certificate for Theorem U (arb ball arithmetic, python-flint), via the extended pair model.

The primary certificate is certify_ut_sos.py (sum-of-squares identity, bound 0.2304...); this script is kept for
cross-checking.  Both share step (1) through ucoeffs.py.

Mathematics (paper/o56.tex, Appendix B.6, "A vertex-grid certificate"): a weaker constant (0.1355...) for the bound
of Theorem 8.7 ("Uniform second-order bound", thm:U, Section 8.8; called Theorem U in this folder), through the
extended pair model and the two-angle reduction of Section 8.4 (Proposition 8.1, prop:R; called Prop. R below):
  K_ext(alpha, beta) := H~ + c G~(alpha, beta) on N~ = span(x0, T0)^perp in E = R^210, with
    H~ = 2I - Hess F^(x0),  G~(a,b) = L(a,b)^T J_ext(a,b)^T J_ext(a,b) L(a,b)  (centred active margins, frame-pulled back).
  If lambda_min(K_ext(a,b)|N~) >= m > 0 for all (a,b), then for every p in T^7 the true K_C(p) = H + (2/C) G
  (C = 2 mu0 / c) satisfies lambda_min(K_C(p)|N_p) >= m  (Prop. R).

Steps checked here (every number is a ball containing the exact value):
  (1) G~(a,b) is a trigonometric polynomial of bidegree <= (6,6); its 169 Fourier coefficients are computed
      exactly by a 13 x 13 DFT of exact evaluations.  G_aff := the part with frequencies in {0, +-3}^2;
      eps_E := 2 x sum of Frobenius norms (||Re||_F + ||Im||_F) of the other coefficients (bound for
      ||G~ - G_aff|| on the torus; the factor 2 is redundant but kept).  Code: ucoeffs.build(..., eps_weight=2).
  (2) G_aff extended to the bidisk via zeta_a = e^{3ia}, zeta_b = e^{3ib}, conj -> conj, is real-affine in each
      zeta separately, so lambda_min((H~ + c G_aff)|N~) is concave in each zeta separately; on the product of two
      circumscribed regular n-gons its minimum is attained at a vertex pair.
  (3) At each of the n^2 vertex pairs: Khat = H~ + c G_aff + T0 T0^T + 3 x0 x0^T/|x0|^2 is positive definite with an
      explicit lower bound (Gershgorin on Q^T Khat Q, Q float, ||Q^T Q - I||_F < 1).  span(x0, T0) is invariant
      (G_KL x0 = G_KL T0 = 0 for all KL, H~ x0 = -2 x0, H~ T0 = 0; checked as balls) so lambda_min(K|N~) >= lambda_min(Khat).
  Output: min over vertices of the certified bound, minus c eps_E.
  (Since T0 T0^T and x0 x0^T vanish on N~, lambda_min(K|N~) >= lambda_min(Khat) holds without the invariance;
  the zero-containment checks of H~ x0 + 2 x0, H~ T0, G_KL x0, G_KL T0 are consistency checks of the encoding.)
Fail-closed: the script tests every vertex pair (Gershgorin bound > 0 and ||Q^T Q - I||_F < 1), nfail == 0, the
final bound > 0, eps_E finite, and the zero-containment consistency checks; if any fails it prints
"NOT CERTIFIED: <reason>" and exits with status 2; so does every other failure (a missing input, an invalid command
line, an exception; certkit's guard).  Printed certified bounds are arb endpoints rounded outward.  The manifest
hashes, before and after the run, this script, certkit.py and the first-party modules ucoeffs.py, extarb.py and
../theorem-A/margin.py.
Usage: python3 -I certify_ut.py [n] [c] [--out DIR]     (defaults n = 32, c = 2)
       -> DIR/out_certify_ut.txt (same text as stdout), DIR/manifest.json; default DIR: runs/certify_ut-<UTC>-<pid>/
"""
import sys, os, time
os.environ.setdefault("OMP_NUM_THREADS", "1"); os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "certkit"))
try:
    import certkit      # first: installs the guard (any later failure prints "NOT CERTIFIED: ..." and exits 2)
except BaseException as e:                              # noqa: BLE001
    print(f"NOT CERTIFIED: cannot import certkit: {e!r}", flush=True)
    sys.exit(2)
import numpy as np
from flint import arb, arb_mat
import extarb as X
import ucoeffs as U
from certkit import lo, hi

ap = certkit.parser(__doc__)
ap.add_argument("n", nargs="?", type=int, default=32, help="polygon size (default 32)")
ap.add_argument("c", nargs="?", default="2", help="penalty c, parsed exactly by arb (default 2)")
args = ap.parse_args()
HERE = os.path.dirname(os.path.abspath(__file__))
CODE = [os.path.join(HERE, "ucoeffs.py"), os.path.join(HERE, "extarb.py"),
        os.path.join(HERE, "..", "theorem-A", "margin.py")]
RUN = certkit.Run(__file__, args.out, inputs=CODE, log_name="out_certify_ut.txt")
NPOLY = args.n
CPEN = arb(args.c)
RUN.require(NPOLY >= 3, "polygon size n must be >= 3")
RUN.require(CPEN > 0, "penalty c must be certified positive")
NE = U.setup(128)
t0 = time.time()
log = RUN.log
log(f"certify_ut: n = {NPOLY}, c = {CPEN}, prec = 128 bits")

# ---- (1) exact data, Fourier coefficients of G~, eps_E and consistency checks (shared module ucoeffs.py)
D = U.build(log, RUN.require, t0, eps_weight=2)
x0m, T0m, Ht, Gc, epsE = D.x0m, D.T0m, D.Ht, D.Gc, D.epsE
frob_upper = U.frob_upper
PI = arb.pi()

# ---- (2)-(3) vertex test
Proj = T0m * T0m.transpose() + x0m * x0m.transpose() * (3 / (x0m.transpose() * x0m)[0, 0])
Base = Ht + Proj + Gc[(0, 0)][0] * CPEN
A30, B30 = Gc[(3, 0)]; A03, B03 = Gc[(0, 3)]; A33, B33 = Gc[(3, 3)]; A3m, B3m = Gc[(3, -3)]
rho = 1 / (PI / NPOLY).cos()
vert = [(rho * (arb(2 * k + 1) / NPOLY).cos_pi(), rho * (arb(2 * k + 1) / NPOLY).sin_pi()) for k in range(NPOLY)]
I = arb_mat([[arb(1) if i == j else arb(0) for j in range(NE)] for i in range(NE)])


def gersh_lower(M):
    best = None
    for i in range(NE):
        s = arb(0)
        for j in range(NE):
            if j != i:
                s += abs(M[i, j])
        lo = (M[i, i] - s).lower()
        best = lo if best is None or lo < best else best
    return best


worst = None; nfail = 0
for ka, (xa, ya) in enumerate(vert):
    for kb, (xb, yb) in enumerate(vert):
        # zeta_a zeta_b = (xa xb - ya yb) + i (xa yb + ya xb);  zeta_a conj(zeta_b) = (xa xb + ya yb) + i (ya xb - xa yb)
        p1r, p1i = xa * xb - ya * yb, xa * yb + ya * xb
        p2r, p2i = xa * xb + ya * yb, ya * xb - xa * yb
        Gv = (A30 * xa - B30 * ya + A03 * xb - B03 * yb + A33 * p1r - B33 * p1i + A3m * p2r - B3m * p2i) * (2 * CPEN)
        Kh = Base + Gv
        Km = X.to_np(Kh); Km = (Km + Km.T) / 2
        ev, Q = np.linalg.eigh(Km)
        Qa = arb_mat(Q.tolist())
        M = Qa.transpose() * Kh * Qa
        E = Qa.transpose() * Qa - I
        e = frob_upper(E)
        g = gersh_lower(M)
        ok = (e < 1) and (g > 0)
        bound = (g / (1 + e)).lower() if ok else arb(-1)
        if not ok or not (bound > 0):
            nfail += 1
            log(f"  vertex pair ({ka}, {kb}) FAILS: ||Q^TQ-I||_F <= {e}, Gershgorin lower {g}")
        if worst is None or bound < worst[0]:
            worst = (bound, ka, kb, ev[0])
    log(f"  row {ka + 1}/{NPOLY} done; worst so far {worst[0]} at vertex {worst[1:3]} (float eig {worst[3]:.5f}) ({time.time() - t0:.0f}s)")
log("vertex pairs failing:", nfail)
RUN.require(nfail == 0, f"{nfail} of {NPOLY * NPOLY} vertex pairs fail the Gershgorin test")
RUN.require(worst is not None and worst[0] > 0, "minimum vertex bound not certified positive")
final = (worst[0] - CPEN * epsE).lower()
log(f"total time {time.time() - t0:.0f}s")
RUN.require(final > 0, f"final bound min_vertices - c eps_E is not positive ({final})")
log("for all (alpha,beta) in T^2: lambda_min(K_ext|N~) >= min_vertices - c eps_E >=", lo(final, 30))
RUN.success(f"CERTIFIED: for all p in T^7: lambda_min(K_C(p)|N_p) >= {lo(final, 30)} with C = 2 mu0 / c in "
            f"[{lo(2 * X.MU0 / CPEN, 30)}, {hi(2 * X.MU0 / CPEN, 30)}]")
