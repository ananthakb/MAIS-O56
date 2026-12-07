"""Cross-check certificate (paper form, Appendix B.6 of paper/o56.pdf): a sum-of-squares identity checked in arb ball arithmetic (python-flint).

Mathematics (paper/o56.tex, Appendix B.6, "The paper form of the sum-of-squares certificate"): an independent
certificate of the bound of Theorem 8.7 ("Uniform second-order bound", thm:U, Section 8.8; called Theorem U in this
folder), by the sum-of-squares method of Lemma 8.4 (Section 8.6) with the same factor as Certified computation 8.6,
but built from separate code; it is not the check of the Lean hypothesis SOSCert (that is certify_lean_hyp.py).
"Prop. R" and "Prop. F'" below are Proposition 8.1 ("Two-angle reduction", Section 8.4) and Proposition 8.3
("Fourier degree", Section 8.5) of paper/o56.tex.
  K_ext(alpha, beta) := H~ + c G~(alpha, beta) on N~ = span(x0, T0)^perp in E = R^210 (Props. R and F').  If
  lambda_min(K_ext(a,b)|N~) >= m > 0 for all (a,b), then lambda_min(K_C(p)|N_p) >= m for every p in T^7,
  with C = 2 mu0 / c  (Prop. R).

Steps checked here (every number is a ball containing the exact value):
  (1) ucoeffs.py (shared with the alternative certificate certify_ut.py): H~, x0, T0 by exact formulas, the 169
      Fourier coefficients Gc of G~ by an exact 13 x 13 DFT, G_aff := the part with frequencies in {0, +-3}^2, and
      eps_E >= ||G~ - G_aff|| on the torus, together with the consistency checks of certify_ut.py (zero-containment
      of H~ x0 + 2 x0, H~ T0, Re/Im G_k x0, Re/Im G_k T0 for k in {0, +-3}^2, and Im G_00).
      eps_E is counted ONCE per frequency pair (ucoeffs eps_weight = 1).  Justification: G~ is a trigonometric
      polynomial of bidegree <= (6,6), so G~(a,b) - G_aff(a,b) = sum_{k not in AFF} Gc_k e^{i k.(a,b)} exactly
      (13 = 2*6 + 1 samples per variable, no aliasing), and by the triangle inequality
        ||G~ - G_aff|| <= sum_k ||Gc_k||_2 <= sum_k ||Re Gc_k + i Im Gc_k||_F <= sum_k (||Re Gc_k||_F + ||Im Gc_k||_F),
      with k and -k as separate terms.  No further factor is needed (certify_ut.py keeps a redundant factor 2).
  (2) With z1 = e^{3i alpha}, z2 = e^{3i beta} and
        Khat(z) := H~ + c G_aff + T0 T0^T + 3 x0 x0^T/|x0|^2 = sum_{e in {-1,0,1}^2} Khat_e z^e,
        Khat_e = c Gc_{3e} (e != 0),   Khat_0 = H~ + c Gc_00 + T0 T0^T + 3 x0 x0^T/|x0|^2,
      and the certificate data F = (F_q), q in MON = [(0,0), (0,1), (1,0), (1,1)], each F_q an r x 210 complex
      matrix of float64 numbers read as exact dyadic rationals (file sos_factors_eps0.2305.npz, r = 516):
        Khat(z) - eps0 I = Psi(z)^* (F^* F) Psi(z) + R(z),     Psi(z) = [z^q I]_{q in MON}   (z on the torus T^2),
      i.e. R_e := Khat_e - eps0 [e = 0] I - (F^*F)_e with (F^*F)_e = sum_{q - p = e} F_p^* F_q (acb_mat, prec bits).
      The script bounds rho := sum_e ||R_e||_F in arb.
  Conclusion.  For z on the torus and v in C^210, v^* Khat(z) v = eps0 |v|^2 + |F Psi(z) v|^2 + v^* R(z) v and
  |v^* R(z) v| <= ||R(z)|| |v|^2 <= rho |v|^2, so lambda_min(Khat(z)) >= eps0 - rho (the sum of Hermitian squares
  |F Psi(z) v|^2 >= 0 needs no eigenvalue computation).  For real unit v in N~ the augmentation vanishes
  (T0^T v = 0, x0^T v = 0), and |v^T c (G~ - G_aff) v| <= c eps_E, hence
        lambda_min(K_ext(alpha, beta)|N~) >= eps0 - rho - c eps_E      for all (alpha, beta).
F was found by an SDP (find_sos/, untrusted search tools); nothing about how it was found is used here.
Fail-closed: the data format (4 x r x 210, complex, finite; eps0 > 0, c > 0), eps_E finite, the consistency checks,
rho finite and the final bound eps0 - rho - c eps_E > 0 are required; if any fails the script prints
"NOT CERTIFIED: <reason>" and exits with status 2; so does every other failure (a missing input, an invalid command
line, an exception; certkit's guard).  Printed certified bounds are arb endpoints rounded outward
(certkit.lo / certkit.hi).  The manifest hashes, before and after the run, the data file, this script, certkit.py and
the first-party modules ucoeffs.py, extarb.py and ../theorem-A/margin.py.
Usage: python3 -I certify_ut_sos.py [data.npz] [--prec P] [--out DIR]   (defaults sos_factors_eps0.2305.npz, 128)
       -> DIR/out_certify_ut_sos.txt (same text as stdout), DIR/manifest.json; default DIR: runs/certify_ut_sos-<UTC>-<pid>/
"""
import sys, os, time
os.environ.setdefault("OMP_NUM_THREADS", "1"); os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, "..", "certkit"))
try:
    import certkit      # first: installs the guard (any later failure prints "NOT CERTIFIED: ..." and exits 2)
except BaseException as e:                              # noqa: BLE001
    print(f"NOT CERTIFIED: cannot import certkit: {e!r}", flush=True)
    sys.exit(2)
import numpy as np
from flint import arb, arb_mat, acb, acb_mat
import extarb as X
import ucoeffs as U
from certkit import lo, hi

ap = certkit.parser(__doc__)
ap.add_argument("data", nargs="?", default=os.path.join(HERE, "sos_factors_eps0.2305.npz"),
                help="certificate data F, eps0, c (default sos_factors_eps0.2305.npz next to this script)")
ap.add_argument("--prec", type=int, default=128, help="arb precision in bits (default 128)")
args = ap.parse_args()
DATA = os.path.abspath(args.data)
CODE = [os.path.join(HERE, "ucoeffs.py"), os.path.join(HERE, "extarb.py"),
        os.path.join(HERE, "..", "theorem-A", "margin.py")]
RUN = certkit.Run(__file__, args.out, inputs=[DATA] + CODE, log_name="out_certify_ut_sos.txt")
log = RUN.log

with np.load(DATA, allow_pickle=False) as DAT:
    F = np.array(DAT["F"]); EPS0F = float(DAT["eps0"]); CF = float(DAT["c"])
NE = U.setup(args.prec)
MON = [(0, 0), (0, 1), (1, 0), (1, 1)]                  # z1^a z2^b, z1 = e^{3 i alpha}, z2 = e^{3 i beta}
RUN.require(F.ndim == 3 and F.shape[0] == len(MON) and F.shape[2] == NE, f"F has shape {F.shape}, expected (4, r, {NE})")
RUN.require(F.dtype == np.complex128, f"F has dtype {F.dtype}, expected complex128")
RUN.require(bool(np.isfinite(F).all()), "F has non-finite entries")
EPS0 = arb(EPS0F); CPEN = arb(CF)                       # exact binary values of the stored floats
RUN.require(EPS0 > 0, "eps0 must be positive")
RUN.require(CPEN > 0, "penalty c must be certified positive")
r = F.shape[1]
t0 = time.time()
log(f"certify_ut_sos: data {os.path.basename(DATA)} (sha256 {certkit.sha256(DATA)[:16]}...), F: {F.shape[0]} x {r} x {NE} "
    f"complex float64 (exact dyadics), eps0 = {EPS0F!r} and c = {CF!r} (exact binary values), prec = {args.prec} bits")

# ---- (1) exact data, Fourier coefficients of G~, eps_E (once per frequency pair) and consistency checks
D = U.build(log, RUN.require, t0, eps_weight=1)
x0m, T0m, Ht, Gc, epsE = D.x0m, D.T0m, D.Ht, D.Gc, D.epsE
log("  (eps_E counted once per frequency pair (k, l) outside {0, +-3}^2; see the docstring)")

# ---- (2) Khat coefficients (acb), Gram coefficients of the SOS data, residual
nx2 = (x0m.transpose() * x0m)[0, 0]
RUN.require(nx2 > 0, "|x0|^2 not certified positive")
Proj = T0m * T0m.transpose() + x0m * x0m.transpose() * (3 / nx2)
I = U.identity(NE)


def to_acb(re, im):
    return acb_mat([[acb(re[i, j], im[i, j]) for j in range(NE)] for i in range(NE)])


Khat = {}
for m in (-1, 0, 1):
    for n in (-1, 0, 1):
        re, im = Gc[(3 * m, 3 * n)]
        re, im = re * CPEN, im * CPEN
        if (m, n) == (0, 0):
            re = re + Ht + Proj - I * EPS0                # Khat_00 - eps0 I
        Khat[(m, n)] = to_acb(re, im)
Fa = [acb_mat([[acb(float(F[q, i, j].real), float(F[q, i, j].imag)) for j in range(NE)] for i in range(r)])
      for q in range(len(MON))]
FaH = [A.conjugate().transpose() for A in Fa]
log(f"SOS data loaded: {r} squares of vector polynomials of bidegree (1,1) ({time.time() - t0:.0f}s)")
rho = arb(0)
for (m, n), Ke in Khat.items():
    S = None
    for pi, p in enumerate(MON):
        for qi, q in enumerate(MON):
            if (q[0] - p[0], q[1] - p[1]) == (m, n):
                T = FaH[pi] * Fa[qi]
                S = T if S is None else S + T
    RUN.require(S is not None, f"no Gram term for coefficient {(m, n)}")
    nr = U.frob_upper(Ke - S)
    log(f"  coefficient e = ({m:2d},{n:2d}): ||Khat_e - eps0 [e=0] I - (F^*F)_e||_F <= {hi(nr, 4, 'e')}")
    rho += nr
rho = rho.upper()
RUN.require(rho.is_finite(), "rho is not finite")
log(f"rho = sum_e ||R_e||_F <= {hi(rho, 4, 'e')};  c eps_E <= {hi(CPEN * epsE, 4, 'e')}")
final = (EPS0 - rho - CPEN * epsE).lower()
log(f"total time {time.time() - t0:.0f}s")
RUN.require(final > 0, f"final bound eps0 - rho - c eps_E is not positive ({final})")
M0_CLAIMED = arb("0.2304")   # the constant m0 of Theorem 8.7 of paper/o56.tex (Theorem U); fail closed if not reached
RUN.require(final >= M0_CLAIMED, f"final bound {final} is below the stated constant m0 = 0.2304")
log("for all (alpha,beta) in T^2: lambda_min(Khat) >= eps0 - rho, hence lambda_min(K_ext|N~) >= eps0 - rho - c eps_E >=",
    lo(final, 30))
RUN.success(f"CERTIFIED: for all p in T^7: lambda_min(K_C(p)|N_p) >= {lo(final, 30)} with C = 2 mu0 / c in "
            f"[{lo(2 * X.MU0 / CPEN, 30)}, {hi(2 * X.MU0 / CPEN, 30)}]")
