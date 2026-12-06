"""Literal arb-ball mirror of the Lean definitions behind `MAIS05.O56.SOSCert` (MAIS05Research/O56Refute/).

Every function below carries the name of the Lean definition it mirrors and follows its formula term by term (same
argument order, same index conventions).  Nothing here is imported from extarb.py / ucoeffs.py: those are used only
for cross-checks in certify_lean_hyp.py.

Lean source -> Python
  MAIS05/Agenda.lean      S3 = Equiv.Perm (Fin 3)            S3 (tuples (g 0, g 1, g 2)), pmul, pinv, is_swap
  Family.lean             ebas, rho, ev, bil, frob (Frobenius inner product of 2x2 real matrices = frobF),
                          pvec, rvec, kappa (κ = 5^(-1/3)), qvec, tIdx, pairIdx, famUVW, fam, Afam
  ExtModel.lean           ExtIdx (EXT_IDX / POS), extEmb, nIdx, uE, vE, wE, eE, zE, ptri, pairTri, logitExt, D1ext,
                          D2ext, D2bil, marginExt, marginD1Ext, marginD2Ext, marginD2Bil, cD1Ext, QbilExt, QformExt,
                          rotM, stdMat, slotLR, frameA, frameB, frameSlot, frameF, frameMap (matrix frame_matrix),
                          x0E, famDir, Tvec
  Certificate.lean        mu0, augE, Qmat (= L^T Q(L x0) L, see qbil_matrix), Kfam
  TrigPoly.lean           samplePt, (dft2 / dft2Mat: in certify_lean_hyp.py)

ExtIdx enumeration (a choice of linear order on the finite type; every Lean statement used is a sum over ExtIdx and
so does not depend on it):
  position(Sum.inl (i, k, g)) = 18 i + 6 k + S3_POS[g],   i < 10, k < 3 (u, v, w),
  position(Sum.inr (j, g))    = 180 + 6 j + S3_POS[g],     j < 5,
  S3 listed as tuples (g 0, g 1, g 2): (0,1,2), (0,2,1), (1,0,2), (1,2,0), (2,0,1), (2,1,0).

Symbolic arguments.  Lean's Qmat_{ij} = QbilExt(L x0; L e_i, L e_j).  Since frameMap is linear, Qmat = L^T Q L with
Q_{pq} = QbilExt(L x0; e_p, e_q).  To get Q, the SAME functions (pairTri, D2bil, marginD1Ext, ...) are evaluated with
h = SymVec('h'), k = SymVec('k'): coordinates of a SymVec are the formal variables h_p, k_q, and the values are
polynomials (class Poly) whose coefficients are arb balls.  The coefficient of h_p k_q is then Q_{pq} (exactly; the
bilinear forms are read off, not differentiated numerically).  The only rewriting is
  sum_{x in A} cD1Ext(h, x) cD1Ext(k, x) = (C^T C)_{pq},   C_{x,p} = coefficient of h_p in cD1Ext(A, θ, h, x),
which is the matrix of a sum of products of two linear forms.
"""
import flint
from flint import arb, arb_mat

# ------------------------------------------------------------------ S3 = Equiv.Perm (Fin 3)
S3 = [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]      # g = (g 0, g 1, g 2)
S3_POS = {g: n for n, g in enumerate(S3)}


def pmul(g, h):
    """Equiv.Perm multiplication: (g * h) x = g (h x)  (Equiv.Perm.mul_apply)."""
    return tuple(g[h[x]] for x in range(3))


def pinv(g):
    r = [0, 0, 0]
    for x in range(3):
        r[g[x]] = x
    return tuple(r)


def swap(x, y):
    t = list(range(3)); t[x] = y; t[y] = x
    return tuple(t)


def is_swap(g):
    """Equiv.Perm.IsSwap g  :<=>  exists x != y, g = swap x y."""
    return any(x != y and g == swap(x, y) for x in range(3) for y in range(3))


# ------------------------------------------------------------------ ExtIdx = (Fin 10 × Fin 3 × S3) ⊕ (Fin 5 × S3)
EXT_IDX = [("inl", i, k, g) for i in range(10) for k in range(3) for g in S3] + \
          [("inr", j, g) for j in range(5) for g in S3]
POS = {x: n for n, x in enumerate(EXT_IDX)}
NE = len(EXT_IDX)
assert NE == 210 and all(POS[("inl", i, k, g)] == 18 * i + 6 * k + S3_POS[g] for i in range(10) for k in range(3) for g in S3)
assert all(POS[("inr", j, g)] == 180 + 6 * j + S3_POS[g] for j in range(5) for g in S3)

# ------------------------------------------------------------------ constants (set by setup)
ZERO = ONE = SQRT2 = SQRT6 = PI = KAPPA = MU0 = None
EBAS = RHO = None


def setup(prec=128):
    global ZERO, ONE, SQRT2, SQRT6, PI, KAPPA, MU0, EBAS, RHO
    flint.ctx.prec = prec
    ZERO, ONE = arb(0), arb(1)
    SQRT2, SQRT6, PI = arb(2).sqrt(), arb(6).sqrt(), arb.pi()
    KAPPA = arb(5) ** (-(arb(1) / 3))                 # κ = (5:ℝ) ^ (-(1/3 : ℝ))
    MU0 = 1 / (9 * KAPPA)                             # μ₀ = 1 / (9 * κ)
    # ebas = ![![1/√2, -1/√2, 0], ![1/√6, 1/√6, -2/√6]]
    EBAS = [[1 / SQRT2, -1 / SQRT2, ZERO], [1 / SQRT6, 1 / SQRT6, -2 / SQRT6]]
    RHO = {g: rho(g) for g in S3}


def rho(g):
    """rho g i j = Σ_k ebas i (g k) * ebas j k."""
    return [[sum((EBAS[i][g[k]] * EBAS[j][k] for k in range(3)), ZERO) for j in range(2)] for i in range(2)]


# ------------------------------------------------------------------ Family.lean
def ev(x):
    return [x.cos(), x.sin()]


def bil(P, X, Q):
    """bil P X Q = Σ_k Σ_l P k * X k l * Q l."""
    return sum((P[k] * X[k][l] * Q[l] for k in range(2) for l in range(2)), ZERO)


def frobF(X, Y):
    """Family.frob X Y = Σ_k Σ_l X k l * Y k l (Frobenius inner product of 2x2 real matrices)."""
    return sum((X[k][l] * Y[k][l] for k in range(2) for l in range(2)), ZERO)


def pvec(alpha, j):
    return ev(alpha + j * PI / 5)


def rvec(beta, j):
    return ev(beta + 3 * j * PI / 5)


def qvec(t, s):
    return ev(t + s * PI / 2)


def tIdx(j):
    return j + 2


def pairIdx(i):
    """pairIdx = finProdFinEquiv.symm: i ↦ (i / 2, i % 2)  (finProdFinEquiv (j, s) = s + 2 j)."""
    return (i // 2, i % 2)


def nIdx(j, s):
    """nIdx j s = pairIdx.symm (j, s) = s + 2 * j."""
    return s + 2 * j


assert all(pairIdx(nIdx(j, s)) == (j, s) for j in range(5) for s in range(2))


def famUVW(p, js, g):
    j, s = js
    return [KAPPA * bil(pvec(p[0], j), RHO[g], qvec(p[tIdx(j)], s)),
            KAPPA * bil(qvec(p[tIdx(j)], s), RHO[g], rvec(p[1], j)),
            KAPPA * bil(pvec(p[0], j), RHO[g], rvec(p[1], j))]


def fam(p):
    """fam p : Param S3 10, as a dict (i, slot, g) -> arb;  fam p x = famUVW p (pairIdx x.1) x.2.2 x.2.1."""
    return {(i, k, g): famUVW(p, pairIdx(i), g)[k] for i in range(10) for k in range(3) for g in S3}


def Afam():
    """Afam = univ.filter fun x ↦ (x.1.1 * x.1.2 * x.2⁻¹).IsSwap, x = ((a, b), c)."""
    return [((a, b), c) for a in S3 for b in S3 for c in S3 if is_swap(pmul(pmul(a, b), pinv(c)))]


# ------------------------------------------------------------------ vectors in ExtE
class NumVec:
    """A numeric vector of ExtE: θ x for x : ExtIdx."""
    __slots__ = ("v",)

    def __init__(self, v):
        self.v = list(v)
        assert len(self.v) == NE

    def __call__(self, x):
        return self.v[POS[x]]


class Poly:
    """Polynomial in formal variables (tag, position) with arb coefficients; monomials are sorted tuples."""
    __slots__ = ("t",)

    def __init__(self, t):
        self.t = t

    def __add__(self, o):
        t = dict(self.t)
        if isinstance(o, Poly):
            for m, c in o.t.items():
                t[m] = t[m] + c if m in t else c
        else:
            t[()] = t[()] + o if () in t else arb(o)
        return Poly(t)

    __radd__ = __add__

    def __neg__(self):
        return Poly({m: -c for m, c in self.t.items()})

    def __sub__(self, o):
        return self + (-o)

    def __rsub__(self, o):
        return (-self) + o

    def __mul__(self, o):
        if isinstance(o, Poly):
            t = {}
            for m1, c1 in self.t.items():
                for m2, c2 in o.t.items():
                    m = m1 + m2 if not m1 or not m2 else tuple(sorted(m1 + m2))
                    c = c1 * c2
                    t[m] = t[m] + c if m in t else c
            return Poly(t)
        return Poly({m: c * o for m, c in self.t.items()})

    __rmul__ = __mul__

    def __truediv__(self, o):
        return Poly({m: c / o for m, c in self.t.items()})


class SymVec:
    """The vector of formal variables (tag, p), p = POS[x]: used to read off matrices of linear/bilinear forms."""
    __slots__ = ("tag", "cache")

    def __init__(self, tag):
        self.tag = tag
        self.cache = {}

    def __call__(self, x):
        p = POS[x]
        if p not in self.cache:
            self.cache[p] = Poly({((self.tag, p),): ONE})
        return self.cache[p]


def extEmb(theta):
    """extEmb θ = toLp (Sum.elim (fun x ↦ θ x) 0); θ : dict (i, k, g) -> arb."""
    return NumVec([theta[(x[1], x[2], x[3])] if x[0] == "inl" else ZERO for x in EXT_IDX])


# ------------------------------------------------------------------ ExtModel.lean §2-4
def uE(th, j, s, a):
    return th(("inl", nIdx(j, s), 0, a))


def vE(th, j, s, b):
    return th(("inl", nIdx(j, s), 1, b))


def wE(th, j, s, c):
    return th(("inl", nIdx(j, s), 2, c))


def eE(th, j, c):
    return th(("inr", j, c))


def zE(th, j, s, a, b):
    return uE(th, j, s, a) + vE(th, j, s, b)


def ptri(z0, z1, w0, w1, e, y0, y1):
    """ptri z0 z1 w0 w1 e y0 y1 = z0 * w0 * y0 + z1 * w1 * y1 + √2 / 2 * e * (z0 * y1 + z1 * y0)."""
    return z0 * w0 * y0 + z1 * w1 * y1 + SQRT2 / 2 * e * (z0 * y1 + z1 * y0)


def pairTri(th, h, k, j, a, b, c):
    return ptri(zE(th, j, 0, a, b), zE(th, j, 1, a, b), wE(h, j, 0, c), wE(h, j, 1, c), eE(h, j, c),
                zE(k, j, 0, a, b), zE(k, j, 1, a, b))


def _sum(it):
    """Σ over a finite family (left to right); the empty sum is 0."""
    s = None
    for t in it:
        s = t if s is None else s + t
    return ZERO if s is None else s


def logitExt(th, a, b, c):
    """Σ_i (θ(inl(i,0,a)) + θ(inl(i,1,b)))^2 θ(inl(i,2,c)) + Σ_j √2 zE θ j 0 a b * zE θ j 1 a b * eE θ j c."""
    return _sum((th(("inl", i, 0, a)) + th(("inl", i, 1, b))) ** 2 * th(("inl", i, 2, c)) for i in range(10)) \
        + _sum(SQRT2 * zE(th, j, 0, a, b) * zE(th, j, 1, a, b) * eE(th, j, c) for j in range(5))


def D1ext(th, h, a, b, c):
    return _sum(2 * pairTri(th, th, h, j, a, b, c) + pairTri(th, h, th, j, a, b, c) for j in range(5))


def D2ext(th, h, a, b, c):
    return _sum(pairTri(h, th, h, j, a, b, c) + 2 * pairTri(th, h, h, j, a, b, c) for j in range(5))


def D2bil(th, h, k, a, b, c):
    return _sum(pairTri(h, th, k, j, a, b, c) + pairTri(th, h, k, j, a, b, c) + pairTri(th, k, h, j, a, b, c)
                for j in range(5))


def marginExt(th, p, c):
    return logitExt(th, p[0], p[1], pmul(p[0], p[1])) - logitExt(th, p[0], p[1], c)


def marginD1Ext(th, h, p, c):
    return D1ext(th, h, p[0], p[1], pmul(p[0], p[1])) - D1ext(th, h, p[0], p[1], c)


def marginD2Ext(th, h, p, c):
    return D2ext(th, h, p[0], p[1], pmul(p[0], p[1])) - D2ext(th, h, p[0], p[1], c)


def marginD2Bil(th, h, k, p, c, d2bil=D2bil):
    return d2bil(th, h, k, p[0], p[1], pmul(p[0], p[1])) - d2bil(th, h, k, p[0], p[1], c)


def cD1Ext(A, th, h, x, total=None):
    """cD1Ext A θ h x = marginD1Ext θ h x.1 x.2 - (Σ_{y ∈ A} marginD1Ext θ h y.1 y.2) / A.card.
    `total` may pass the (x-independent) sum Σ_{y ∈ A} marginD1Ext θ h y.1 y.2 when already computed."""
    if total is None:
        total = _sum(marginD1Ext(th, h, y[0], y[1]) for y in A)
    return marginD1Ext(th, h, x[0], x[1]) - total / len(A)


def inner(h, k):
    return _sum(h(x) * k(x) for x in EXT_IDX)


def QbilExt(mu0, C, A, th, h, k):
    """2 * inner h k - 2 * μ₀ * Σ_{x ∈ A} marginD2Bil θ h k x.1 x.2 + 2 * μ₀ / C * Σ_{x ∈ A} cD1Ext A θ h x * cD1Ext A θ k x."""
    th_ = _sum(marginD1Ext(th, h, y[0], y[1]) for y in A)
    tk_ = _sum(marginD1Ext(th, k, y[0], y[1]) for y in A)
    return 2 * inner(h, k) - 2 * mu0 * _sum(marginD2Bil(th, h, k, x[0], x[1]) for x in A) \
        + 2 * mu0 / C * _sum(cD1Ext(A, th, h, x, th_) * cD1Ext(A, th, k, x, tk_) for x in A)


def QformExt(mu0, C, A, th, h):
    tot = _sum(marginD1Ext(th, h, y[0], y[1]) for y in A)
    return 2 * inner(h, h) - 2 * mu0 * _sum(marginD2Ext(th, h, x[0], x[1]) for x in A) \
        + 2 * mu0 / C * _sum((marginD1Ext(th, h, x[0], x[1]) - tot / len(A)) ** 2 for x in A)


def qbil_matrix(mu0, C, A, th):
    """Q_{pq} = QbilExt μ₀ C A θ e_p e_q, read off from the same formulas with symbolic h, k (see module docstring).
    Returns (Q, parts) with parts = (Inner, B, Cm): Q = 2 Inner - 2 μ₀ B + (2 μ₀ / C) Cmᵀ Cm."""
    H, K = SymVec("h"), SymVec("k")
    # 2 * inner h k
    ip = inner(H, K)
    Inner = [[ZERO] * NE for _ in range(NE)]
    for m, c in ip.t.items():
        (t1, p), (t2, q) = m
        assert t1 == "h" and t2 == "k"
        Inner[p][q] += c
    # Σ_{x ∈ A} marginD2Bil θ h k x.1 x.2   (D2bil memoised per (a, b, c): a pure function of its arguments)
    memo = {}

    def d2bil_memo(th_, h_, k_, a, b, c):
        key = (a, b, c)
        if key not in memo:
            memo[key] = D2bil(th_, h_, k_, a, b, c)
        return memo[key]
    Bp = _sum(marginD2Bil(th, H, K, x[0], x[1], d2bil=d2bil_memo) for x in A)
    B = [[ZERO] * NE for _ in range(NE)]
    for m, c in Bp.t.items():
        if not m:
            raise RuntimeError("constant term in a bilinear form")
        (t1, p), (t2, q) = m
        assert t1 == "h" and t2 == "k"
        B[p][q] += c
    # rows of cD1Ext A θ h x (linear forms in h)
    tot = _sum(marginD1Ext(th, H, y[0], y[1]) for y in A)
    Cm = [[ZERO] * NE for _ in range(len(A))]
    for r, x in enumerate(A):
        lf = cD1Ext(A, th, H, x, tot)
        for m, c in lf.t.items():
            if len(m) != 1:
                raise RuntimeError("cD1Ext is not linear in h")
            (t1, p), = m
            Cm[r][p] += c
    Inner, B, Cm = arb_mat(Inner), arb_mat(B), arb_mat(Cm)
    Q = 2 * Inner - (2 * mu0) * B + (2 * mu0 / C) * (Cm.transpose() * Cm)
    return Q, (Inner, B, Cm)


# ------------------------------------------------------------------ ExtModel.lean §5-6: the frame map
def rotM(t):
    return [[t.cos(), -t.sin()], [t.sin(), t.cos()]]


def _mm(X, Y):
    return [[X[i][0] * Y[0][k] + X[i][1] * Y[1][k] for k in range(2)] for i in range(2)]


def _tr(X):
    return [[X[0][0], X[1][0]], [X[0][1], X[1][1]]]


def stdMat(g):
    """stdMat g = of fun k l ↦ (1/3) * Σ_x g x * rho x k l;  g : dict S3 -> arb."""
    return [[(arb(1) / 3) * _sum(g[x] * RHO[x][k][l] for x in S3) for l in range(2)] for k in range(2)]


def slotLR(L, R, g):
    """slotLR L R g = fun x ↦ g x + frob (L * stdMat g * Rᵀ - stdMat g) (rho x)."""
    A = stdMat(g)
    LAR = _mm(_mm(L, A), _tr(R))
    D = [[LAR[k][l] - A[k][l] for l in range(2)] for k in range(2)]
    return {x: g[x] + frobF(D, RHO[x]) for x in S3}


def frameA(alpha, k):
    return ZERO if k == 1 else alpha


def frameB(beta, k):
    return ZERO if k == 0 else beta


def frameSlot(alpha, beta, k, g):
    return slotLR(rotM(frameA(alpha, k)), rotM(frameB(beta, k)), g)


def frameF(alpha, beta, f):
    """frameF α β f: inl (i, k, g) ↦ frameSlot α β k (g' ↦ f (inl (i, k, g'))) g;
    inr (j, g) ↦ frameSlot α β 2 (g' ↦ f (inr (j, g'))) g.  f, result: NumVec."""
    out = [None] * NE
    for i in range(10):
        for k in range(3):
            r = frameSlot(alpha, beta, k, {g: f(("inl", i, k, g)) for g in S3})
            for g in S3:
                out[POS[("inl", i, k, g)]] = r[g]
    for j in range(5):
        r = frameSlot(alpha, beta, 2, {g: f(("inr", j, g)) for g in S3})
        for g in S3:
            out[POS[("inr", j, g)]] = r[g]
    return NumVec(out)


def frame_matrix(alpha, beta):
    """The matrix of frameMap α β (column q = frameF α β e_q).  By the definition of frameF the image of a basis
    vector of slot (i, k) (resp. ε_j) is supported on that slot and equals frameSlot α β k δ_h (resp. k = 2) there."""
    blocks = []
    for k in range(3):
        blk = [[None] * 6 for _ in range(6)]
        for hpos, h in enumerate(S3):
            col = frameSlot(alpha, beta, k, {g: (ONE if g == h else ZERO) for g in S3})
            for gpos, g in enumerate(S3):
                blk[gpos][hpos] = col[g]
        blocks.append(blk)
    L = [[ZERO] * NE for _ in range(NE)]
    for i in range(10):
        for k in range(3):
            o = POS[("inl", i, k, S3[0])]
            for a in range(6):
                for b in range(6):
                    L[o + a][o + b] = blocks[k][a][b]
    for j in range(5):
        o = POS[("inr", j, S3[0])]
        for a in range(6):
            for b in range(6):
                L[o + a][o + b] = blocks[2][a][b]
    return arb_mat(L)


# ------------------------------------------------------------------ ExtModel.lean §8-9: x0E, famDir, Tvec
def x0E():
    """x₀E = extEmb (fam 0)."""
    return extEmb(fam([ZERO] * 7))


def famDir(p, v):
    """The explicit derivative DΦ(p) v (ExtModel.famDir), as a dict (i, slot, g) -> arb."""
    out = {}
    for i in range(10):
        j, s = pairIdx(i)
        for g in S3:
            R = RHO[g]
            u = KAPPA * (v[0] * bil(ev(p[0] + j * PI / 5 + PI / 2), R, qvec(p[tIdx(j)], s))
                         + v[tIdx(j)] * bil(pvec(p[0], j), R, ev(p[tIdx(j)] + s * PI / 2 + PI / 2)))
            vv = KAPPA * (v[tIdx(j)] * bil(ev(p[tIdx(j)] + s * PI / 2 + PI / 2), R, rvec(p[1], j))
                          + v[1] * bil(qvec(p[tIdx(j)], s), R, ev(p[1] + 3 * j * PI / 5 + PI / 2)))
            w = KAPPA * (v[0] * bil(ev(p[0] + j * PI / 5 + PI / 2), R, rvec(p[1], j))
                         + v[1] * bil(pvec(p[0], j), R, ev(p[1] + 3 * j * PI / 5 + PI / 2)))
            out[(i, 0, g)], out[(i, 1, g)], out[(i, 2, g)] = u, vv, w
    return out


def Tvec(k):
    """Tvec k = extEmb (famDir 0 (EuclideanSpace.single k 1))."""
    return extEmb(famDir([ZERO] * 7, [ONE if m == k else ZERO for m in range(7)]))


# ------------------------------------------------------------------ Certificate.lean
def augE(T, x0):
    """augE i j = Σ_k Tvec k i * Tvec k j + 3 * x₀E i * x₀E j / ‖x₀E‖ ^ 2."""
    n2 = _sum(x0.v[i] ** 2 for i in range(NE))
    return arb_mat([[_sum(T[k].v[i] * T[k].v[j] for k in range(7)) + 3 * x0.v[i] * x0.v[j] / n2
                     for j in range(NE)] for i in range(NE)])


def samplePt(M, a):
    """samplePt M a = 2 * π * a / M."""
    return 2 * PI * a / M


def Kfam_sample(alpha, beta, A, x0, aug, C=None):
    """Kfam α β = Qmat μ₀ α β + augE, Qmat C α β = of fun i j ↦ QbilExt μ₀ C Afam (L x₀E) (L e_i) (L e_j).
    Computed as Lᵀ Q(L x₀E) L + augE (frameMap is linear).  Returns (K, L, theta)."""
    C = MU0 if C is None else C
    L = frame_matrix(alpha, beta)
    xm = arb_mat([[t] for t in x0.v])
    tv = L * xm
    theta = NumVec([tv[i, 0] for i in range(NE)])
    Q, _ = qbil_matrix(MU0, C, A, theta)
    return L.transpose() * Q * L + aug, L, theta
