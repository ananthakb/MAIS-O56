"""Step (1) of the Theorem U certificates, shared by certify_ut_sos.py (primary) and certify_ut.py (alternative):
exact (arb ball) construction of H~, x0, T0 and of the Fourier coefficients of G~, and the remainder bound eps_E.

Mathematics (paper/o56.tex, Sections 8.4-8.5: the extended pair model and Proposition 8.1 "Two-angle reduction"
(Prop. R), the frame angles and Proposition 8.3 "Fourier degree" (Prop. F'); the exact DFT is Lemma B.1):
  E = R^210 (extended pair model), x0 = Phi(0), T0 = the 7 tangent vectors at x0, N~ = span(x0, T0)^perp,
    H~ = 2I - Hess F^(x0),   G~(a, b) = L(a,b)^T J_ext(a,b)^T J_ext(a,b) L(a,b)
  (J_ext: centred active-margin Jacobian at L(a,b) x0; L(a,b): frame matrix).  Every entry of J_ext L is a
  trigonometric polynomial of degree <= 3 in a and in b, so G~ has bidegree <= (6,6) and
    G~(a, b) = sum_{|k|, |l| <= 6} Gc[(k, l)] e^{i(k a + l b)}   exactly,
  where Gc[(k, l)] = (1/169) sum_{m, n} G~(a_m, b_n) e^{-i(k a_m + l b_n)} on the 13 x 13 grid a_m = 2 pi m/13
  (13 = 2*6 + 1 points per variable: no aliasing).  Gc[(k, l)] is stored as the pair (Re, Im) of real arb_mat.
  G_aff = the part with (k, l) in AFF = {0, +-3}^2;  eps_E >= sum_{(k,l) not in AFF} weight (||Re Gc||_F + ||Im Gc||_F).
  For weight >= 1 this bounds ||G~ - G_aff|| (spectral norm) on the whole torus: ||sum_k Gc_k e^{ik.t}|| <=
  sum_k ||Gc_k||_2 <= sum_k ||Re Gc_k + i Im Gc_k||_F <= sum_k (||Re Gc_k||_F + ||Im Gc_k||_F), the sum running over
  every frequency pair k = (k, l) outside AFF (k and -k are two separate terms).  certify_ut.py uses weight 2
  (historical, twice as conservative); certify_ut_sos.py uses weight 1.

Consistency checks (balls containing 0; they confirm the encoding, the certificates do not depend on them):
  H~ x0 + 2 x0, H~ T0, Re/Im Gc[k] x0 and Re/Im Gc[k] T0 for k in AFF, Im Gc[(0,0)].

Usage:  import ucoeffs as U; U.setup(128); D = U.build(log, require, t0, eps_weight)
  D.x0 (list of arb), D.T0 (7 lists), D.x0m (210 x 1), D.T0m (210 x 7), D.Ht (210 x 210 arb_mat), D.Gc (dict over
  all 169 frequency pairs), D.epsE (exact upper bound, arb).  log(*args) prints, require(cond, reason) fails closed.
"""
import os
import sys
import time
from types import SimpleNamespace

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from flint import arb, arb_mat
import extarb as X

NG = 13
FREQS = list(range(-6, 7))
AFF_HALF = [(0, 0), (3, 0), (0, 3), (3, 3), (3, -3)]          # AFF = AFF_HALF and its negatives (9 pairs)
AFF = sorted(set(AFF_HALF) | {(-k, -l) for (k, l) in AFF_HALF})


def setup(prec=128):
    X.setup(prec)
    return X.NE


def maxabs(M):
    return max(abs(M[i, j]).upper() for i in range(M.nrows()) for j in range(M.ncols()))


def frob_upper(M):
    """Exact upper bound (arb with zero radius) for the Frobenius norm of every matrix in the ball matrix M."""
    s = arb(0)
    for i in range(M.nrows()):
        for j in range(M.ncols()):
            s += abs(M[i, j]).upper() * abs(M[i, j]).upper()
    return s.sqrt().upper()


def contains0(M):
    return all(M[i, j].contains(0) for i in range(M.nrows()) for j in range(M.ncols()))


def identity(n):
    return arb_mat([[arb(1) if i == j else arb(0) for j in range(n)] for i in range(n)])


def base_data():
    """x0, T0 (exact formulas) and H~ = 2I - Hess F^(x0) (exact Hessian formula)."""
    NE = X.NE
    x0 = X.base_point(); T0 = X.tangent()
    x0m = arb_mat([[a] for a in x0])
    T0m = arb_mat([[T0[k][i] for k in range(7)] for i in range(NE)])
    Ht = arb_mat([[arb(2) if i == j else arb(0) for j in range(NE)] for i in range(NE)]) - X.hess_F(x0)
    return SimpleNamespace(x0=x0, T0=T0, x0m=x0m, T0m=T0m, Ht=Ht, NE=NE)


def check_base(D, log, require):
    log("H~ x0 + 2 x0 contains 0, max |.| <=", maxabs(D.Ht * D.x0m + 2 * D.x0m))
    log("H~ T0 contains 0, max |.| <=", maxabs(D.Ht * D.T0m))
    require(contains0(D.Ht * D.x0m + 2 * D.x0m), "consistency: H~ x0 + 2 x0 ball excludes 0")
    require(contains0(D.Ht * D.T0m), "consistency: H~ T0 ball excludes 0")


def fourier_coefficients(x0m, log, t0):
    """Gc[(k, l)] = (Re, Im) for all (k, l) in [-6, 6]^2: exact evaluations on the 13 x 13 grid, separable DFT."""
    NE = X.NE
    PI = arb.pi()
    ang = [2 * PI * m / NG for m in range(NG)]
    Gs = {}
    for ma in range(NG):
        for mb in range(NG):
            L = X.frame_matrix(ang[ma], ang[mb])
            xv = L * x0m
            J = X.jac_margins([xv[k, 0] for k in range(NE)]) * L
            Gs[(ma, mb)] = J.transpose() * J
    log(f"grid evaluations done ({time.time() - t0:.0f}s)")
    cs = {(k, m): (k * ang[m]).cos() for k in FREQS for m in range(NG)}
    sn = {(k, m): (k * ang[m]).sin() for k in FREQS for m in range(NG)}
    # step 1: over beta: P[(ma, L)] = (1/13) sum_mb G(ma, mb) e^{-i L b_mb}  (Re, Im)
    P = {}
    for ma in range(NG):
        for Lf in FREQS:
            re = sum((Gs[(ma, mb)] * cs[(Lf, mb)] for mb in range(1, NG)), Gs[(ma, 0)] * cs[(Lf, 0)])
            im = sum((Gs[(ma, mb)] * sn[(Lf, mb)] for mb in range(1, NG)), Gs[(ma, 0)] * sn[(Lf, 0)])
            P[(ma, Lf)] = (re * (arb(1) / NG), im * (arb(-1) / NG))
    del Gs
    # step 2: over alpha
    Gc = {}
    for K in FREQS:
        for Lf in FREQS:
            re = None; im = None
            for ma in range(NG):
                c_, s_ = cs[(K, ma)], sn[(K, ma)]
                pr, pi_ = P[(ma, Lf)]
                # (pr + i pi)(c - i s) = (pr c + pi s) + i (pi c - pr s)
                r = pr * c_ + pi_ * s_; q = pi_ * c_ - pr * s_
                re = r if re is None else re + r; im = q if im is None else im + q
            Gc[(K, Lf)] = (re * (arb(1) / NG), im * (arb(1) / NG))
    del P
    log(f"DFT done ({time.time() - t0:.0f}s)")
    return Gc


def eps_E(Gc, weight=1):
    """Exact upper bound of sum over the frequency pairs outside AFF of weight (||Re||_F + ||Im||_F)."""
    e = arb(0)
    for key, (re, im) in Gc.items():
        if key in AFF:
            continue
        e += weight * (frob_upper(re) + frob_upper(im))
    return e.upper()


def check_fourier(D, log, require):
    for key in AFF_HALF:
        re, im = D.Gc[key]
        log(f"  G_{key}: ||Re||_F <= {frob_upper(re)}, ||Im||_F <= {frob_upper(im)}; "
            f"max|G x0| <= {maxabs(re * D.x0m)}, max|G T0| <= {maxabs(re * D.T0m)}, {maxabs(im * D.T0m)}")
        for part, nm in ((re, "Re"), (im, "Im")):
            require(contains0(part * D.x0m) and contains0(part * D.T0m),
                    f"consistency: {nm} G_{key} x0 or {nm} G_{key} T0 ball excludes 0")
    log("  imag part of G_(0,0) max |.| <=", maxabs(D.Gc[(0, 0)][1]))
    require(contains0(D.Gc[(0, 0)][1]), "consistency: Im G_(0,0) ball excludes 0")


def build(log, require, t0, eps_weight):
    """Step (1) with its consistency checks, in the order (and with the log lines) of certify_ut.py."""
    D = base_data()
    check_base(D, log, require)
    D.Gc = fourier_coefficients(D.x0m, log, t0)
    D.epsE = eps_E(D.Gc, eps_weight)
    require(D.epsE.is_finite(), "eps_E is not finite")
    log("eps_E (bound on ||G~ - G_aff|| on the torus) <=", D.epsE)
    check_fourier(D, log, require)
    return D
