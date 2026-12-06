"""Exact (arb ball) construction of the extended pair model at the family base points.

Conventions as in ../theorem-A/margin.py: S3 ordered lexicographically with the identity first; theta flat,
index (i, t, g) -> i*18 + t*6 + g (t = 0, 1, 2 for u, v, w); the extended space E = R^180 (+) R^30 appends
eps_j (j = 0..4, 6 values each).  Extended output
    f_ext(a,b,c) = sum_i z_i(a,b)^2 w_i(c) + sqrt2 sum_j z_{2j}(a,b) z_{2j+1}(a,b) eps_j(c),  z_i = u_i(a) + v_i(b).
Every number is an arb ball containing the exact value.
"""
import sys
import itertools
import numpy as np
import flint
from flint import arb, arb_mat

sys.path.insert(0, __import__("os").path.normpath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)), "..", "theorem-A")))
from margin import S3

ELS, MUL, INV, SGN, CHISTD = S3()
n = 6
NE = 210


def setup(prec=128):
    flint.ctx.prec = prec
    global S2, KAP, MU0, RHO, Pj, Rj, Qs, ROWS, NU
    S2 = arb(2).sqrt()
    s6 = arb(6).sqrt()
    Bm = [[1 / S2, -1 / S2, arb(0)], [1 / s6, 1 / s6, -2 / s6]]

    def rho(g):
        P = [[arb(1) if g[x] == y else arb(0) for x in range(3)] for y in range(3)]
        return [[sum((Bm[i][y] * P[y][x] * Bm[k][x] for y in range(3) for x in range(3)), arb(0))
                 for k in range(2)] for i in range(2)]
    RHO = [rho(g) for g in ELS]
    KAP = arb(5) ** (arb(-1) / 3)
    MU0 = 1 / (9 * KAP)
    e = lambda num, den: [(arb(num) / den).cos_pi(), (arb(num) / den).sin_pi()]
    Pj = [e(j, 5) for j in range(5)]
    Rj = [e(3 * j, 5) for j in range(5)]
    Qs = [[arb(1), arb(0)], [arb(0), arb(1)]]
    # active rows (a, b, ab, c): abc^-1 a transposition  <=>  sgn(ab) != sgn(c)
    ROWS = [(a, b, MUL[a, b], c) for a in range(n) for b in range(n) for c in range(n)
            if c != MUL[a, b] and SGN[MUL[a, b]] != SGN[c]]
    if len(ROWS) != 108:
        raise RuntimeError(f"expected 108 active rows, found {len(ROWS)}")
    # nu = D^T 1_A on the cube (a,b,c)
    NU = {}
    for (a, b, y, c) in ROWS:
        NU[(a, b, y)] = NU.get((a, b, y), 0) + 1
        NU[(a, b, c)] = NU.get((a, b, c), 0) - 1
    # check homomorphism
    for a in range(n):
        for b in range(n):
            for i in range(2):
                for k in range(2):
                    if not (RHO[a][i][0] * RHO[b][0][k] + RHO[a][i][1] * RHO[b][1][k] - RHO[MUL[a, b]][i][k]).contains(0):
                        raise RuntimeError(f"std representation is not a homomorphism at ({a},{b},{i},{k})")


def Jrot(x):
    return [-x[1], x[0]]


def form(x, g, y):
    R = RHO[g]
    return x[0] * (R[0][0] * y[0] + R[0][1] * y[1]) + x[1] * (R[1][0] * y[0] + R[1][1] * y[1])


def phi(x, y):
    return [form(x, g, y) for g in range(n)]


def zero6():
    return [arb(0)] * n


def base_point():
    """x0 = Phi(0) in E (eps = 0)."""
    th = []
    for j in range(5):
        for q in Qs:
            th += [KAP * t for t in phi(Pj[j], q)] + [KAP * t for t in phi(q, Rj[j])] + [KAP * t for t in phi(Pj[j], Rj[j])]
    return th + [arb(0)] * 30


def tangent():
    """The 7 family tangent vectors at x0 (exact derivative formulas), as a list of 7 vectors of length 210."""
    cols = []
    for kind in ["alpha", "beta"] + [("t", jj) for jj in range(5)]:
        out = []
        for j in range(5):
            for qi, q in enumerate(Qs):
                p, r = Pj[j], Rj[j]
                if kind == "alpha":
                    u = [KAP * t for t in phi(Jrot(p), q)]; v = zero6(); w = [KAP * t for t in phi(Jrot(p), r)]
                elif kind == "beta":
                    u = zero6(); v = [KAP * t for t in phi(q, Jrot(r))]; w = [KAP * t for t in phi(p, Jrot(r))]
                else:
                    if j == kind[1]:
                        u = [KAP * t for t in phi(p, Jrot(q))]; v = [KAP * t for t in phi(Jrot(q), r)]; w = zero6()
                    else:
                        u = v = w = zero6()
                out += u + v + w
        cols.append(out + [arb(0)] * 30)
    return cols


def frame_blocks(alpha, beta):
    """6x6 matrices (as nested lists) of the frame rotation on functions: u: A -> R_a A, v: B -> B R_b^T,
    w and eps: C -> R_a C R_b^T; trivial and sign parts fixed.  alpha, beta are arb angles (radians)."""
    ca, sa, cb, sb = alpha.cos(), alpha.sin(), beta.cos(), beta.sin()
    Ra = [[ca, -sa], [sa, ca]]; Rb = [[cb, -sb], [sb, cb]]
    I2 = [[arb(1), arb(0)], [arb(0), arb(1)]]
    mm = lambda X, Y: [[X[i][0] * Y[0][k] + X[i][1] * Y[1][k] for k in range(2)] for i in range(2)]
    tr = lambda X: [[X[0][0], X[1][0]], [X[0][1], X[1][1]]]
    inner = lambda X, Y: X[0][0] * Y[0][0] + X[0][1] * Y[0][1] + X[1][0] * Y[1][0] + X[1][1] * Y[1][1]

    def block(Lm, Rm):
        # (L u)(g) = proj_triv,sgn u (g) + (1/3) sum_h u(h) <L rho(h) R^T, rho(g)>
        M = [[None] * n for _ in range(n)]
        for g in range(n):
            for h in range(n):
                M[g][h] = (arb(1 + int(SGN[g]) * int(SGN[h])) / 6) + inner(mm(mm(Lm, RHO[h]), tr(Rm)), RHO[g]) / 3
        return M
    return block(Ra, I2), block(I2, Rb), block(Ra, Rb)


def frame_matrix(alpha, beta):
    Lu, Lv, Lw = frame_blocks(alpha, beta)
    L = [[arb(0)] * NE for _ in range(NE)]
    for i in range(10):
        for t, B in enumerate((Lu, Lv, Lw)):
            o = i * 18 + t * 6
            for g in range(n):
                for h in range(n):
                    L[o + g][o + h] = B[g][h]
    for j in range(5):
        o = 180 + 6 * j
        for g in range(n):
            for h in range(n):
                L[o + g][o + h] = Lw[g][h]
    return arb_mat(L)


def jac_margins(x):
    """Centred active-margin Jacobian (108 x 210) of f_ext at x (x: list of 210 arbs with eps = 0 assumed)."""
    u = [[x[i * 18 + g] for g in range(n)] for i in range(10)]
    v = [[x[i * 18 + 6 + g] for g in range(n)] for i in range(10)]
    w = [[x[i * 18 + 12 + g] for g in range(n)] for i in range(10)]

    def grad_f(a, b, c):
        """sparse gradient of f_ext(a,b,c) at x (eps = 0): dict index -> arb."""
        d = {}
        z = [u[i][a] + v[i][b] for i in range(10)]
        for i in range(10):
            t = 2 * z[i] * w[i][c]
            d[i * 18 + a] = d.get(i * 18 + a, arb(0)) + t
            d[i * 18 + 6 + b] = d.get(i * 18 + 6 + b, arb(0)) + t
            d[i * 18 + 12 + c] = d.get(i * 18 + 12 + c, arb(0)) + z[i] * z[i]
        for j in range(5):
            d[180 + 6 * j + c] = d.get(180 + 6 * j + c, arb(0)) + S2 * z[2 * j] * z[2 * j + 1]
        return d
    rows = []
    for (a, b, y, c) in ROWS:
        r = [arb(0)] * NE
        for k, val in grad_f(a, b, y).items():
            r[k] += val
        for k, val in grad_f(a, b, c).items():
            r[k] -= val
        rows.append(r)
    mean = [sum((rows[k][col] for k in range(108)), arb(0)) / 108 for col in range(NE)]
    return arb_mat([[rows[k][col] - mean[col] for col in range(NE)] for k in range(108)])


def hess_F(x):
    """Hessian of F^ = mu0 <nu, f_ext> at x (eps = 0), 210 x 210 arb_mat."""
    u = [[x[i * 18 + g] for g in range(n)] for i in range(10)]
    v = [[x[i * 18 + 6 + g] for g in range(n)] for i in range(10)]
    w = [[x[i * 18 + 12 + g] for g in range(n)] for i in range(10)]
    Hm = [[arb(0)] * NE for _ in range(NE)]

    def add(p, q, val):
        Hm[p][q] += val
        if p != q:
            Hm[q][p] += val
    for (a, b, c), nu in NU.items():
        if nu == 0:
            continue
        nu = arb(nu)
        z = [u[i][a] + v[i][b] for i in range(10)]
        for i in range(10):
            ua, vb, wc = i * 18 + a, i * 18 + 6 + b, i * 18 + 12 + c
            # f_i = z^2 w: d2/dz2 = 2w ; d2/dz dw = 2z
            add(ua, ua, nu * 2 * w[i][c]); add(vb, vb, nu * 2 * w[i][c]); add(ua, vb, nu * 2 * w[i][c])
            add(ua, wc, nu * 2 * z[i]); add(vb, wc, nu * 2 * z[i])
        for j in range(5):
            ec = 180 + 6 * j + c
            for k, partner in ((2 * j, 2 * j + 1), (2 * j + 1, 2 * j)):
                # sqrt2 z_k z_partner eps: d2/dz_k d eps = sqrt2 z_partner  (eps = 0 kills the z z terms)
                add(k * 18 + a, ec, nu * S2 * z[partner]); add(k * 18 + 6 + b, ec, nu * S2 * z[partner])
    return arb_mat([[MU0 * Hm[p][q] for q in range(NE)] for p in range(NE)])


def to_np(M):
    return np.array([[float(M[i, j]) for j in range(M.ncols())] for i in range(M.nrows())])
