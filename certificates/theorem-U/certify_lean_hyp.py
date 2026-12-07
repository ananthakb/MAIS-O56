"""Checks the finite Lean hypothesis `MAIS05.O56.SOSCert Y ε₀ η δ` (MAIS05Research/O56Refute/Certificate.lean) in arb
ball arithmetic (python-flint), by mirroring the Lean definitions literally (module leanmodel.py).

SOSCert Y ε₀ η δ  :=  (1) Σ_{e ∈ box} SOS.frob (resid (khatOf Kfam) Y ε₀ e) ≤ η
                       (2) epsE Kfam ≤ δ
                       (3) 0 < ε₀ − η − δ.
  Kfam α β = Qmat μ₀ α β + augE  (210 × 210, indexed by ExtIdx; enumeration in leanmodel.py);
  cfMat K k l = dft2Mat 13 (K ⬝ map ofReal) k l = (1/13²) Σ_{a,b<13} K(2πa/13, 2πb/13) exp(−i(k·2πa/13 + l·2πb/13));
  khatOf K e = cfMat K (3 e.1) (3 e.2);  box = {−1,0,1}²;  offIdx = [−6,6]² minus {(3e₁, 3e₂) : e ∈ box};
  resid Khat Y ε₀ e = Khat e − [e = 0] ε₀ I − Σ_{p,q ∈ Fin 2 × Fin 2, q − p = e} (Y p)ᴴ (Y q);
  SOS.frob A = √(Σ_{i,j} |A_ij|²) (complex Frobenius norm);  epsE K = Σ_{kl ∈ offIdx} frob (cfMat K kl.1 kl.2).

Data.  Y q = F[MON.index(q)] · P, where F (4 × r × 210 complex float64, read as exact dyadic rationals) and ε₀ are
read from the .npz (default sos_factors_eps0.2305.npz), MON = [(0,0), (0,1), (1,0), (1,1)] = (q.1, q.2), and P is the
210 × 210 permutation matrix mapping Lean coordinates to the extarb.py coordinates in which F is stored:
P[σ(p), p] = 1, i.e. (Y q)[:, p] = F[q][:, σ(p)], σ(position of x : ExtIdx) = extarb position of the same coordinate
(extarb: (i, slot, g) -> 18 i + 6 slot + g, ε_j(g) -> 180 + 6 j + g, with g the index of the permutation in
theorem-A/margin.S3()).  With the ExtIdx enumeration of leanmodel.py σ is the identity; the script derives σ from
the two conventions and checks it numerically (x₀, T_k and K samples).  Y is data: any choice is legitimate, the
residual is always computed against the Lean-defined K̂.

Computed (every number a ball containing the exact value, prec bits):
  the 169 samples Kfam(2πa/13, 2πb/13) by the Lean formulas (Qmat = Lᵀ Q(L x₀E) L, Q read off QbilExt with symbolic
  arguments; L = frameMap by frameSlot/slotLR/stdMat; x₀E = extEmb (fam 0); Tvec by famDir), the 169 DFT coefficients
  cfMat (separable sum, exactly the dft2 formula), η := upper endpoint of Σ_e frob(resid_e), δ := upper endpoint of
  Σ_{offIdx} frob(cfMat), and m₀ := lower endpoint of ε₀ − η − δ.  Decimal values η_dec ≥ η and δ_dec ≥ δ
  (outward rounded) are also printed and (3) is re-checked for them in exact rational arithmetic.
Cross-checks (logged, not used in the bound): (a) Lean Kfam vs Pᵀ (H̃ + 2 G̃ + T₀T₀ᵀ + 3 x₀x₀ᵀ/|x₀|²) P from
extarb/ucoeffs at a few sample points, also split into the Hessian and penalty parts and the frame matrices;
(b) x₀E vs x0, Tvec vs T0; (c) symmetry of every Kfam sample; (d) the cubic expansion of logitExt / marginExt,
D2bil(θ,h,h) = D2ext, symmetry of D2bil, logitExt = Σ_j pairTri, a central finite difference, QbilExt / QformExt
evaluated directly on random vectors vs the matrix Q, and frameF (literal) vs the matrix L on a random vector;
(e) Prop. F' (Proposition 8.3, "Fourier degree", of paper/o56.tex) sanity: Kfam at an off-grid point vs its reconstruction Σ_{|k|,|l|≤6} e^{i(kα+lβ)} cfMat(k,l).
Fail-closed: data format, c = 2 (the Lean statement fixes C = μ₀, i.e. penalty 2μ₀/C = 2), Afam.card = 108,
symmetry, η, δ finite and ε₀ − η − δ > 0 are required; otherwise "NOT CERTIFIED: <reason>", exit status 2.  Every
other failure (a missing input, an invalid command line, an exception) also prints "NOT CERTIFIED: <reason>" and
exits with status 2 (certkit's guard).  The manifest hashes, before and after the run, the data file, this script,
certkit.py and the first-party modules leanmodel.py, ucoeffs.py, extarb.py and ../theorem-A/margin.py.
Usage: python3 -I certify_lean_hyp.py [data.npz] [--prec P] [--out DIR]
       -> DIR/out_certify_lean_hyp.txt, DIR/manifest.json; default DIR: runs/certify_lean_hyp-<UTC>-<pid>/
"""
import sys, os, time, random
os.environ.setdefault("OMP_NUM_THREADS", "1"); os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, "..", "certkit"))
try:
    import certkit      # first: installs the guard (any later failure prints "NOT CERTIFIED: ..." and exits 2)
except BaseException as e:                              # noqa: BLE001
    print(f"NOT CERTIFIED: cannot import certkit: {e!r}", flush=True)
    sys.exit(2)
from fractions import Fraction
import numpy as np
from flint import arb, arb_mat, acb, acb_mat
import leanmodel as LM
from certkit import lo, hi

ap = certkit.parser(__doc__)
ap.add_argument("data", nargs="?", default=os.path.join(HERE, "sos_factors_eps0.2305.npz"),
                help="factor data F and eps0 (default sos_factors_eps0.2305.npz next to this script)")
ap.add_argument("--prec", type=int, default=128, help="arb precision in bits (default 128)")
args = ap.parse_args()
DATA = os.path.abspath(args.data)
CODE = [os.path.join(HERE, "leanmodel.py"), os.path.join(HERE, "ucoeffs.py"), os.path.join(HERE, "extarb.py"),
        os.path.join(HERE, "..", "theorem-A", "margin.py")]
RUN = certkit.Run(__file__, args.out, inputs=[DATA] + CODE, log_name="out_certify_lean_hyp.txt")
log, require = RUN.log, RUN.require
t0 = time.time()

LM.setup(args.prec)
NE = LM.NE
MON = [(0, 0), (0, 1), (1, 0), (1, 1)]                      # Lean q = (q.1, q.2) ∈ Fin 2 × Fin 2; qmon z q = z1^q.1 z2^q.2
with np.load(DATA, allow_pickle=False) as DAT:
    F = np.array(DAT["F"]); EPS0F = float(DAT["eps0"]); CF = float(DAT["c"])
require(F.ndim == 3 and F.shape[0] == 4 and F.shape[2] == NE, f"F has shape {F.shape}, expected (4, r, {NE})")
require(F.dtype == np.complex128, f"F has dtype {F.dtype}, expected complex128")
require(bool(np.isfinite(F).all()), "F has non-finite entries")
require(CF == 2.0, f"data penalty c = {CF}, but the Lean statement fixes C = mu0 (penalty 2 mu0 / C = 2)")
EPS0 = arb(EPS0F)
r = F.shape[1]
log(f"certify_lean_hyp: data {os.path.basename(DATA)} (sha256 {certkit.sha256(DATA)[:16]}...), F: 4 x {r} x {NE} "
    f"complex float64 (exact dyadics), eps0 = {EPS0F!r} (exact binary value {Fraction(EPS0F)}), prec = {args.prec} bits")
log("ExtIdx enumeration: inl (i, k, g) -> 18 i + 6 k + pos(g), inr (j, g) -> 180 + 6 j + pos(g); "
    "S3 = Equiv.Perm (Fin 3) as (g 0, g 1, g 2) in the order " + " ".join("".join(map(str, g)) for g in LM.S3))

# ------------------------------------------------------------------ the coordinate map σ (Lean -> extarb) and P
import extarb as X
import ucoeffs as U
U.setup(args.prec)
EX_ELS = [tuple(int(t) for t in g) for g in X.ELS]           # extarb / margin.S3: g[x] = image of x


def extarb_pos(x):
    if x[0] == "inl":
        _, i, k, g = x
        return i * 18 + k * 6 + EX_ELS.index(g)
    _, j, g = x
    return 180 + 6 * j + EX_ELS.index(g)


SIGMA = [extarb_pos(x) for x in LM.EXT_IDX]
require(sorted(SIGMA) == list(range(NE)), "sigma is not a bijection")
# the S3 multiplication conventions agree: extarb MUL[a, b] = index of a∘b, Lean (a * b) x = a (b x)
require(all(EX_ELS[int(X.MUL[EX_ELS.index(a), EX_ELS.index(b)])] == LM.pmul(a, b) for a in LM.S3 for b in LM.S3),
        "extarb and Lean S3 multiplications differ")
log(f"sigma (Lean position -> extarb position) is the identity: {SIGMA == list(range(NE))}; P = permutation matrix of sigma")

# ------------------------------------------------------------------ fixed data: Afam, x₀E, Tvec, augE
A = LM.Afam()
require(len(A) == 108, f"Afam.card = {len(A)}, expected 108")
ex_rows = sorted(((EX_ELS[a], EX_ELS[b]), EX_ELS[c]) for (a, b, y, c) in X.ROWS)
log(f"Afam: {len(A)} elements; equal to extarb's active rows (a, b, c): {sorted(A) == ex_rows}")
EX_ROWS = [((EX_ELS[a], EX_ELS[b]), EX_ELS[c]) for (a, b, y, c) in X.ROWS]
ROWPERM = [EX_ROWS.index(x) for x in A]
x0 = LM.x0E()
T = [LM.Tvec(k) for k in range(7)]
aug = LM.augE(T, x0)
n2 = sum((t * t for t in x0.v), arb(0))
log(f"|x0E|^2 = {n2} (90 kappa^2 = {90 * LM.KAPPA ** 2}); mu0 = {LM.MU0}")

# (b) x₀E vs x0, Tvec vs T0
Dx = U.base_data()
dx0 = max(abs(x0.v[p] - Dx.x0[SIGMA[p]]).upper() for p in range(NE))
dT = max(abs(T[k].v[p] - Dx.T0[k][SIGMA[p]]).upper() for k in range(7) for p in range(NE))
ok_b = all((x0.v[p] - Dx.x0[SIGMA[p]]).contains(0) for p in range(NE)) and \
    all((T[k].v[p] - Dx.T0[k][SIGMA[p]]).contains(0) for k in range(7) for p in range(NE))
log(f"(b) max |x0E - P^T x0| <= {hi(dx0, 3, 'e')}, max_k |Tvec k - P^T T0_k| <= {hi(dT, 3, 'e')}; all balls contain 0: {ok_b}")

# ------------------------------------------------------------------ the 169 samples
NG = 13
ANG = [LM.samplePt(NG, a) for a in range(NG)]
KS = {}
sym_max = arb(0)
for a in range(NG):
    for b in range(NG):
        K, L, th = LM.Kfam_sample(ANG[a], ANG[b], A, x0, aug)
        S = (K - K.transpose()).entries()
        require(all(s.contains(0) for s in S), f"(c) Kfam sample ({a},{b}) is not symmetric")
        sym_max = max(sym_max, max(abs(s).upper() for s in S))
        KS[(a, b)] = K
    log(f"  samples a = {a}: done ({time.time() - t0:.0f}s)")
log(f"(c) all 169 samples symmetric: max |K - K^T| <= {hi(sym_max, 3, 'e')}")


def maxabs_list(es):
    return max(abs(e).upper() for e in es)


# (a) cross-check against extarb / ucoeffs at a few sample points
nx2 = (Dx.x0m.transpose() * Dx.x0m)[0, 0]
ProjX = Dx.T0m * Dx.T0m.transpose() + Dx.x0m * Dx.x0m.transpose() * (3 / nx2)
Pm = arb_mat([[arb(1) if SIGMA[p] == q else arb(0) for p in range(NE)] for q in range(NE)])   # P[σ(p), p] = 1
worst = arb(0); all_in = True
for (a, b) in [(0, 0), (1, 2), (5, 11), (12, 7)]:
    al, be = ANG[a], ANG[b]
    Lx = X.frame_matrix(al, be)
    xv = Lx * Dx.x0m
    J = X.jac_margins([xv[k, 0] for k in range(NE)]) * Lx
    Gt = J.transpose() * J
    Kx = Pm.transpose() * (Dx.Ht + 2 * Gt + ProjX) * Pm
    d = (KS[(a, b)] - Kx).entries()
    inside = all(e.contains(0) for e in d)
    all_in = all_in and inside
    worst = max(worst, maxabs_list(d))
    # split: frame matrix, Hessian part, penalty part
    L = LM.frame_matrix(al, be)
    th = LM.NumVec([(L * arb_mat([[t] for t in x0.v]))[i, 0] for i in range(NE)])
    Q, (Inner, B, Cm) = LM.qbil_matrix(LM.MU0, LM.MU0, A, th)
    dL = maxabs_list((L - Pm.transpose() * Lx * Pm).entries())
    dH = maxabs_list((L.transpose() * (2 * Inner - 2 * LM.MU0 * B) * L - Pm.transpose() * Dx.Ht * Pm).entries())
    CL = Cm * L
    dG = maxabs_list((CL.transpose() * CL - Pm.transpose() * Gt * Pm).entries())
    JP = J * Pm                                            # rows in extarb ROWS order -> Lean Afam order
    dJ = maxabs_list((CL - arb_mat([[JP[ROWPERM[t], c] for c in range(NE)] for t in range(len(A))])).entries())
    log(f"(a) sample ({a:2d},{b:2d}): max|Kfam - P^T K_extarb P| <= {hi(maxabs_list(d), 3, 'e')} (all balls contain 0: "
        f"{inside}); frame |L - P^T L_x P| <= {hi(dL, 3, 'e')}; Hessian |L^T(2I - 2mu0 B(Lx0))L - P^T H~ P| <= "
        f"{hi(dH, 3, 'e')}; penalty |(C L)^T (C L) - P^T G~ P| <= {hi(dG, 3, 'e')}, |C L - J_ext L P| <= {hi(dJ, 3, 'e')}")
log(f"(a) overall max discrepancy <= {hi(worst, 3, 'e')}; every entry ball contains 0: {all_in}")

# (d) sanity checks of the literal formulas on random points
rng = random.Random(20261206)


def rvec_():
    return LM.NumVec([arb(rng.uniform(-1, 1)) for _ in range(NE)])


thR, hR, kR = rvec_(), rvec_(), rvec_()
TVS = [(t, LM.NumVec([thR.v[i] + t * hR.v[i] for i in range(NE)])) for t in (arb(1) / 2, arb(1), arb(3))]
cub = arb(0); bil_sym = arb(0); bil_self = arb(0); pair_eq = arb(0); cub_ok = True
for (p1, p2) in [(LM.S3[i], LM.S3[j]) for i in range(6) for j in range(6)]:
    for c in LM.S3:
        f0 = LM.logitExt(thR, p1, p2, c)
        d1 = LM.D1ext(thR, hR, p1, p2, c); d2 = LM.D2ext(thR, hR, p1, p2, c); fh = LM.logitExt(hR, p1, p2, c)
        for t, tv in TVS:
            e = LM.logitExt(tv, p1, p2, c) - (f0 + t * d1 + t * t * d2 + t ** 3 * fh)
            cub = max(cub, abs(e).upper()); cub_ok = cub_ok and e.contains(0)
        e = LM.D2bil(thR, hR, kR, p1, p2, c) - LM.D2bil(thR, kR, hR, p1, p2, c)
        bil_sym = max(bil_sym, abs(e).upper()); cub_ok = cub_ok and e.contains(0)
        e = LM.D2bil(thR, hR, hR, p1, p2, c) - d2
        bil_self = max(bil_self, abs(e).upper()); cub_ok = cub_ok and e.contains(0)
        e = f0 - LM._sum(LM.pairTri(thR, thR, thR, j, p1, p2, c) for j in range(5))
        pair_eq = max(pair_eq, abs(e).upper()); cub_ok = cub_ok and e.contains(0)
log(f"(d) logitExt(θ + t h) = f + t D1ext + t^2 D2ext + t^3 f(h) (216 triples, t in {{1/2,1,3}}): max err <= {hi(cub, 3, 'e')}; "
    f"|D2bil(h,k) - D2bil(k,h)| <= {hi(bil_sym, 3, 'e')}; |D2bil(h,h) - D2ext| <= {hi(bil_self, 3, 'e')}; "
    f"|logitExt - Σ_j pairTri| <= {hi(pair_eq, 3, 'e')}; all balls contain 0: {cub_ok}")
mx = arb(0); mok = True
for x in A[:20]:
    tv = LM.NumVec([thR.v[i] + hR.v[i] for i in range(NE)])
    e = LM.marginExt(tv, x[0], x[1]) - (LM.marginExt(thR, x[0], x[1]) + LM.marginD1Ext(thR, hR, x[0], x[1])
                                         + LM.marginD2Ext(thR, hR, x[0], x[1]) + LM.marginExt(hR, x[0], x[1]))
    mx = max(mx, abs(e).upper()); mok = mok and e.contains(0)
log(f"(d) marginExt_add on 20 elements of Afam: max err <= {hi(mx, 3, 'e')}; contains 0: {mok}")
# float central finite differences (independent of the algebra above)
thf = np.array([float(t.mid()) for t in thR.v]); hf = np.array([float(t.mid()) for t in hR.v])
fd1 = fd2 = 0.0
for (p1, p2, c) in [(LM.S3[1], LM.S3[3], LM.S3[4]), (LM.S3[0], LM.S3[5], LM.S3[2]), (LM.S3[2], LM.S3[2], LM.S3[0])]:
    def f(s):
        return float(LM.logitExt(LM.NumVec([arb(float(v)) for v in thf + s * hf]), p1, p2, c).mid())
    eps = 1e-4
    d1n = (f(eps) - f(-eps)) / (2 * eps); d2n = (f(eps) - 2 * f(0) + f(-eps)) / (eps * eps)
    fd1 = max(fd1, abs(d1n - float(LM.D1ext(thR, hR, p1, p2, c).mid())))
    fd2 = max(fd2, abs(d2n - 2 * float(LM.D2ext(thR, hR, p1, p2, c).mid())))
log(f"(d) float central differences (step 1e-4): |Δf/2ε - D1ext| <= {fd1:.2e}, |Δ²f/ε² - 2 D2ext| <= {fd2:.2e}")
# QbilExt / QformExt directly on random vectors vs the matrix Q (θ = L x0 at sample (1,2)), and frameF vs L
L = LM.frame_matrix(ANG[1], ANG[2])
thS = LM.NumVec([(L * arb_mat([[t] for t in x0.v]))[i, 0] for i in range(NE)])
Q, _ = LM.qbil_matrix(LM.MU0, LM.MU0, A, thS)
hm, km = arb_mat([[t] for t in hR.v]), arb_mat([[t] for t in kR.v])
e1 = LM.QbilExt(LM.MU0, LM.MU0, A, thS, hR, kR) - (hm.transpose() * Q * km)[0, 0]
e2 = LM.QformExt(LM.MU0, LM.MU0, A, thS, hR) - (hm.transpose() * Q * hm)[0, 0]
fF = LM.frameF(ANG[1], ANG[2], hR)
e3 = [fF.v[i] - (L * hm)[i, 0] for i in range(NE)]
log(f"(d) QbilExt(Lx0; h, k) - hᵀQk = {e1}; QformExt(Lx0; h) - hᵀQh = {e2}; max|frameF h - L h| <= "
    f"{hi(maxabs_list(e3), 3, 'e')}; all contain 0: {e1.contains(0) and e2.contains(0) and all(e.contains(0) for e in e3)}")
log(f"cross-checks done ({time.time() - t0:.0f}s)")

# ------------------------------------------------------------------ cfMat: the 13 x 13 DFT (dft2Mat)
FREQS = list(range(-6, 7))
CS = {(k, m): (k * ANG[m]).cos() for k in FREQS for m in range(NG)}
SN = {(k, m): (k * ANG[m]).sin() for k in FREQS for m in range(NG)}
# exp(-i(k α_a + l β_b)) = exp(-i k α_a) exp(-i l β_b);  step 1 over b: Pb[(a, l)] = Σ_b K(a,b) exp(-i l β_b)
Pb = {}
for a in range(NG):
    for l in FREQS:
        re = KS[(a, 0)] * CS[(l, 0)]; im = KS[(a, 0)] * (-SN[(l, 0)])
        for b in range(1, NG):
            re = re + KS[(a, b)] * CS[(l, b)]; im = im + KS[(a, b)] * (-SN[(l, b)])
        Pb[(a, l)] = (re, im)
del KS
CF_ = {}
inv169 = 1 / arb(NG) ** 2                                   # 1 / (M : ℂ) ^ 2
for k in FREQS:
    for l in FREQS:
        re = im = None
        for a in range(NG):
            c_, s_ = CS[(k, a)], -SN[(k, a)]                # exp(-i k α_a) = c_ + i s_
            pr, pi_ = Pb[(a, l)]
            rr = pr * c_ - pi_ * s_; ii = pr * s_ + pi_ * c_
            re = rr if re is None else re + rr; im = ii if im is None else im + ii
        CF_[(k, l)] = (re * inv169, im * inv169)
del Pb
log(f"DFT (cfMat, 169 frequency pairs) done ({time.time() - t0:.0f}s)")

# (e) Prop. F' (Proposition 8.3 of paper/o56.tex) sanity check: at an off-grid point, Kfam(α, β) = Σ_{|k|,|l| ≤ 6} exp(i(kα + lβ)) cfMat(k, l)
#     (true when every entry has degree ≤ 6 in each variable; aliasing from higher degrees would show up here)
alE, beE = arb("0.7310585786300049"), arb("-2.0943951023931957")
KE, _, _ = LM.Kfam_sample(alE, beE, A, x0, aug)
rec_re = KE * 0; rec_im = KE * 0
for (k, l), (re, im) in CF_.items():
    ph = k * alE + l * beE
    c_, s_ = ph.cos(), ph.sin()
    rec_re = rec_re + re * c_ - im * s_; rec_im = rec_im + re * s_ + im * c_
dE = (KE - rec_re).entries() + rec_im.entries()
log(f"(e) off-grid (alpha, beta) = (0.7310585786300049, -2.0943951023931957): max |Kfam - Σ e^{{i(k α + l β)}} cfMat(k,l)| "
    f"<= {hi(maxabs_list(dE), 3, 'e')}; all balls contain 0: {all(e.contains(0) for e in dE)}")


def sqrt_up(s):
    """Upper bound (exact arb) of √t for the true value t ≥ 0 contained in the ball s (a ball around a sum of squares
    may reach below 0; its upper endpoint is still an upper bound of t)."""
    return s.upper().sqrt().upper()


def frob_cplx(re, im):
    """Upper bound (exact arb) of √(Σ |re_ij + i im_ij|²) for every matrix in the ball (re, im)."""
    s = arb(0)
    for x in re.entries():
        s += x * x
    for x in im.entries():
        s += x * x
    return sqrt_up(s)


BOX = [(e1_, e2_) for e1_ in (-1, 0, 1) for e2_ in (-1, 0, 1)]
AFF = {(3 * e[0], 3 * e[1]) for e in BOX}
OFF = [(k, l) for k in FREQS for l in FREQS if (k, l) not in AFF]
require(len(OFF) == 160, "offIdx should have 160 elements")
delta = arb(0); worst_off = (None, arb(0))
for kl in OFF:
    fr = frob_cplx(*CF_[kl])
    delta += fr
    if fr > worst_off[1]:
        worst_off = (kl, fr)
delta = delta.upper()
require(delta.is_finite(), "delta is not finite")
log(f"(2) epsE Kfam = Σ_offIdx frob(cfMat) <= delta = {hi(delta, 4, 'e')}  (largest single term {hi(worst_off[1], 3, 'e')} at "
    f"{worst_off[0]})")
im00 = maxabs_list(CF_[(0, 0)][1].entries())
conj_ok = all(all(e.contains(0) for e in (CF_[(k, l)][0] - CF_[(-k, -l)][0]).entries()) and
              all(e.contains(0) for e in (CF_[(k, l)][1] + CF_[(-k, -l)][1]).entries()) for (k, l) in AFF)
log(f"  consistency: max |Im cfMat(0,0)| <= {hi(im00, 3, 'e')}; cfMat(-k,-l) = conj cfMat(k,l) on the affine modes: {conj_ok}")

# ------------------------------------------------------------------ resid and η
Yq = {}
for idx, q in enumerate(MON):
    Fq = F[idx]
    Yq[q] = acb_mat([[acb(float(Fq[i, SIGMA[p]].real), float(Fq[i, SIGMA[p]].imag)) for p in range(NE)] for i in range(r)])
YqH = {q: Y.conjugate().transpose() for q, Y in Yq.items()}
log(f"Y loaded: Y q = F[q] P, {r} x {NE} each ({time.time() - t0:.0f}s)")
I = acb_mat([[acb(1) if i == j else acb(0) for j in range(NE)] for i in range(NE)])
eta = arb(0)
for e in BOX:
    re, im = CF_[(3 * e[0], 3 * e[1])]                      # khatOf Kfam e = cfMat Kfam (3 e.1) (3 e.2)
    R = acb_mat(re) + acb_mat(im) * acb(0, 1)
    if e == (0, 0):
        R = R - I * EPS0
    for p in MON:
        for q in MON:
            if (q[0] - p[0], q[1] - p[1]) == e:             # qdiff p q = e
                R = R - YqH[p] * Yq[q]
    s = arb(0)
    for z in R.entries():
        s += z.real * z.real + z.imag * z.imag
    fr = sqrt_up(s)
    if e == (0, 0) and Fraction(EPS0F) != Fraction(str(EPS0F)):
        # the same residual for the decimal ε₀' = str(eps0) (e.g. 461/2000), for a Lean instance stated with decimals
        EPS0_DEC = arb(Fraction(str(EPS0F)).numerator) / Fraction(str(EPS0F)).denominator
        s2 = arb(0)
        for z in (R + I * (EPS0 - EPS0_DEC)).entries():
            s2 += z.real * z.real + z.imag * z.imag
        fr0_dec, fr0 = sqrt_up(s2), fr
    log(f"  e = ({e[0]:2d},{e[1]:2d}): frob(resid e) <= {hi(fr, 4, 'e')}")
    eta += fr
eta = eta.upper()
require(eta.is_finite(), "eta is not finite")
log(f"(1) Σ_box frob(resid) <= eta = {hi(eta, 4, 'e')}")
if Fraction(EPS0F) != Fraction(str(EPS0F)):
    eta_alt = (eta - fr0 + fr0_dec).upper()
    m0_alt = (EPS0_DEC - eta_alt - delta).lower()
    log(f"  (variant, not used below: with the decimal eps0' = {Fraction(str(EPS0F))} instead of the binary float, "
        f"frob(resid 0) <= {hi(fr0_dec, 4, 'e')}, eta' <= {hi(eta_alt, 4, 'e')}, eps0' - eta' - delta >= {lo(m0_alt, 30)})")
m0 = (EPS0 - eta - delta).lower()
log(f"(3) eps0 - eta - delta >= m0 = {lo(m0, 30)}")
log(f"total time {time.time() - t0:.0f}s")
require(m0 > 0, f"eps0 - eta - delta is not certified positive ({m0})")
# decimal witnesses for η and δ (rounded up), and (3) for them in exact rational arithmetic
eta_dec, delta_dec = hi(eta, 3, "e"), hi(delta, 3, "e")
m0_dec = Fraction(EPS0F) - Fraction(eta_dec) - Fraction(delta_dec)
require(m0_dec > 0, "eps0 - eta_dec - delta_dec is not positive")
log(f"decimal witnesses: eta = {eta_dec} >= Σ_box frob(resid), delta = {delta_dec} >= epsE Kfam; "
    f"eps0 - eta - delta >= {lo(m0_dec, 30)} > 0 (exact rationals)")
RUN.success(f"CERTIFIED: SOSCert Y eps0 eta delta with eps0 = {EPS0F!r} (exact binary), eta = {eta_dec}, "
            f"delta = {delta_dec}; eps0 - eta - delta >= {lo(m0, 30)}")
