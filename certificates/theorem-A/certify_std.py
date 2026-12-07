"""Certificate (arb ball arithmetic, python-flint) for the std-only family point d = Phi(0)
(alpha = beta = 0, t = 0, kap = 5^(-1/3)), S3, x^2, width 10: the base point theta_star of paper/o56.tex.

Mathematics (paper/o56.tex, Section 8.11 "A local certificate at one point"): this script is Certified computation 8.10
("Local certificate", cert:A), from which the text proves Theorem 8.11 ("Local trap", thm:A; called Theorem A in this
folder); it is listed among the independent cross-check certificates of Appendix B.6.  Neither the main theorem nor
the Lean proof uses it (Lean proves the rank statement (3) at every point of the family, famD_injective).

Checked in arb (every number is a ball containing the exact value):
  (1) margins: the 108 'transposition' constraints equal 1, the other 72 equal 3/2;
  (2) KKT with the uniform multiplier mu_k = mu0 = 1/(9 kap) on the 108 active constraints:
      2 d - sum_k mu_k grad s_k(d) = 0  (balls containing 0, radius printed);
  (3) T = d/d(alpha, beta, t_0..t_4) of the family map (exact derivative formulas) has rank 7
      (Gershgorin on T^T T) and T^T d = 0 (balls);
  (4) H T = 0 and G T = 0 (balls), H = 2I - Hess(sum mu_k s_k)(d), G = sum mu_k g_k g_k^T,
      g_k = grad s_k - mean_mu grad s;
  (5) MAIN: the AUGMENTED matrix K_C + T T^T + 3 d d^T/|d|^2 (K_C = H + (2/C) G, C = 1/100) is positive
      definite: Gershgorin on Q^T K Q with Q float orthogonal (used as exact numbers) and ||Q^T Q - I||_F < 1.
      Since T T^T and d d^T vanish on N_d = span(d, T)^perp, this gives positivity of K_C on N_d with the same
      lower bound.  The literal (unaugmented) K_C is NOT positive definite: K_C d = -2 d and K_C T = 0.
Floating point is used only to produce Q.
Fail-closed: every condition (1)-(5) (and the representation / active-set checks) is tested; if any fails the
script prints "NOT CERTIFIED: <reason>" and exits with status 2; so does every other failure (a missing input, an
invalid command line, an exception; certkit's guard).  Printed lower bounds are arb lower endpoints
rounded down, printed upper bounds arb upper endpoints rounded up (certkit.lo / certkit.hi).  The manifest hashes,
before and after the run, this script, certkit.py and the first-party module margin.py.
Usage: python3 -I certify_std.py [--out DIR]   -> DIR/out_certify_std.txt, DIR/manifest.json
       (default DIR: runs/certify_std-<UTC time>-<pid>/; committed files are never overwritten)
"""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "certkit"))
os.environ.setdefault("OMP_NUM_THREADS", "1"); os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
try:
    import certkit      # first: installs the guard (any later failure prints "NOT CERTIFIED: ..." and exits 2)
except BaseException as e:                              # noqa: BLE001
    print(f"NOT CERTIFIED: cannot import certkit: {e!r}", flush=True)
    sys.exit(2)
import time
import numpy as np
import flint
from flint import arb, arb_mat
from margin import S3, Margin
from certkit import lo, hi

args = certkit.parser(__doc__).parse_args()
RUN = certkit.Run(__file__, args.out, inputs=[os.path.join(os.path.dirname(os.path.abspath(__file__)), "margin.py")],
                  log_name="out_certify_std.txt")
flint.ctx.prec = 200
t0 = time.time()
els, mul, inv, sgn, chistd = S3()
n, m = 6, 10
N = 3 * m * n

# ---- exact std representation (orthonormal basis of the plane x+y+z=0)
s2, s6 = arb(2).sqrt(), arb(6).sqrt()
Bm = [[1 / s2, -1 / s2, arb(0)], [1 / s6, 1 / s6, -2 / s6]]
def rho(g):
    P = [[arb(1) if g[x] == y else arb(0) for x in range(3)] for y in range(3)]   # P[y][x] = 1 iff g(x) = y
    return [[sum((Bm[i][y] * P[y][x] * Bm[k][x] for y in range(3) for x in range(3)), arb(0))
             for k in range(2)] for i in range(2)]
RHO = [rho(g) for g in els]
# check homomorphism
for a in range(n):
    for b in range(n):
        for i in range(2):
            for k in range(2):
                val = RHO[a][i][0] * RHO[b][0][k] + RHO[a][i][1] * RHO[b][1][k] - RHO[mul[a, b]][i][k]
                RUN.require(val.contains(0), f"std representation is not a homomorphism at ({a},{b},{i},{k})")

def form(x, g, y):      # x^T rho(g) y
    R = RHO[g]
    return sum((x[i] * R[i][k] * y[k] for i in range(2) for k in range(2)), arb(0))

def e(num, den):        # unit vector at angle pi*num/den, exact balls
    t = arb(num) / den
    return [t.cos_pi(), t.sin_pi()]
Jrot = lambda x: [-x[1], x[0]]
kap = arb(5) ** (arb(-1) / 3)
P = [e(j, 5) for j in range(5)]
R_ = [e(3 * j, 5) for j in range(5)]
Q0 = [arb(1), arb(0)]; Q1 = [arb(0), arb(1)]

def neuron(p, q, r):
    return ([kap * form(p, g, q) for g in range(n)], [kap * form(q, g, r) for g in range(n)],
            [kap * form(p, g, r) for g in range(n)])

theta = []
for j in range(5):
    for q in (Q0, Q1):
        u, v, w = neuron(P[j], q, R_[j]); theta += u + v + w
# tangent vectors: d/dalpha (p -> J p), d/dbeta (r -> J r), d/dt_j (q -> J q in pair j)
def tang(kind, jj=None):
    out = []
    for j in range(5):
        for q in (Q0, Q1):
            p, r = P[j], R_[j]
            if kind == "alpha":
                u = [kap * form(Jrot(p), g, q) for g in range(n)]; v = [arb(0)] * n
                w = [kap * form(Jrot(p), g, r) for g in range(n)]
            elif kind == "beta":
                u = [arb(0)] * n; v = [kap * form(q, g, Jrot(r)) for g in range(n)]
                w = [kap * form(p, g, Jrot(r)) for g in range(n)]
            else:
                if j == jj:
                    u = [kap * form(p, g, Jrot(q)) for g in range(n)]
                    v = [kap * form(Jrot(q), g, r) for g in range(n)]
                else:
                    u = [arb(0)] * n; v = [arb(0)] * n
                w = [arb(0)] * n
            out += u + v + w
    return out
Tcols = [tang("alpha"), tang("beta")] + [tang("t", jj) for jj in range(5)]

# ---- margins, Jacobian, Hessian of sum mu s
Mf = Margin(mul, m)
rows = Mf.rows                                    # (a, b, y=ab, c)
U = lambda i, g: theta[i * 18 + g]; V = lambda i, g: theta[i * 18 + 6 + g]; W = lambda i, g: theta[i * 18 + 12 + g]
sig = {(i, a, b): U(i, a) + V(i, b) for i in range(m) for a in range(n) for b in range(n)}
f = {(a, b, c): sum((sig[i, a, b] * sig[i, a, b] * W(i, c) for i in range(m)), arb(0)) for a in range(n) for b in range(n) for c in range(n)}
s = [f[a, b, y] - f[a, b, c] for (a, b, y, c) in rows]
transp = lambda g: sgn[g] == -1
active = [transp(mul[mul[a, b], inv[c]]) for (a, b, y, c) in rows]
RUN.require(sum(active) == 108, f"expected 108 active (transposition) constraints, found {sum(active)}")
ok_margin = all((sk - 1).contains(0) for sk, A in zip(s, active) if A) and \
            all((sk - arb(3) / 2).contains(0) for sk, A in zip(s, active) if not A)
def amax(vals):                                    # exact max of exact arb upper bounds
    out = arb(0)
    for v in vals:
        out = out.max(arb(v))
    return out
rad_margin = amax(sk.rad() for sk in s)

def jf(a, b, c):        # gradient of f(a,b,c) as dict index -> arb
    g = {}
    for i in range(m):
        t2 = 2 * sig[i, a, b] * W(i, c)
        g[i * 18 + a] = g.get(i * 18 + a, arb(0)) + t2
        g[i * 18 + 6 + b] = g.get(i * 18 + 6 + b, arb(0)) + t2
        g[i * 18 + 12 + c] = sig[i, a, b] * sig[i, a, b]
    return g
Jrows = []
for (a, b, y, c) in rows:
    row = [arb(0)] * N
    for k_, val in jf(a, b, y).items(): row[k_] += val
    for k_, val in jf(a, b, c).items(): row[k_] -= val
    Jrows.append(row)
mu0 = 1 / (9 * kap)
kkt = [2 * theta[k_] - mu0 * sum((Jrows[r][k_] for r in range(len(rows)) if active[r]), arb(0)) for k_ in range(N)]
ok_kkt = all(x.contains(0) for x in kkt)
rad_kkt = amax(x.abs_upper() for x in kkt)

nu = {}
for (a, b, y, c), A in zip(rows, active):
    if A:
        nu[a, b, y] = nu.get((a, b, y), arb(0)) + mu0
        nu[a, b, c] = nu.get((a, b, c), arb(0)) - mu0
Hs = [[arb(0)] * N for _ in range(N)]
for a in range(n):
    for b in range(n):
        for i in range(m):
            nw = sum((nu.get((a, b, c), arb(0)) * W(i, c) for c in range(n)), arb(0))
            ia, ib = i * 18 + a, i * 18 + 6 + b
            for (k1, k2) in ((ia, ia), (ia, ib), (ib, ia), (ib, ib)):
                Hs[k1][k2] += 2 * nw
            for c in range(n):
                if (a, b, c) in nu:
                    t2 = 2 * sig[i, a, b] * nu[a, b, c]
                    ic = i * 18 + 12 + c
                    for k_ in (ia, ib):
                        Hs[k_][ic] += t2; Hs[ic][k_] += t2
H = arb_mat(N, N)
for i in range(N):
    for j in range(N):
        H[i, j] = (2 if i == j else 0) - Hs[i][j]
JA = arb_mat(108, N)
ra = [r for r in range(len(rows)) if active[r]]
for ii, r in enumerate(ra):
    for k_ in range(N):
        JA[ii, k_] = Jrows[r][k_]
gbar = arb_mat(1, N)
for k_ in range(N):
    gbar[0, k_] = sum((JA[ii, k_] for ii in range(108)), arb(0)) / 108
G = mu0 * (JA.transpose() * JA - 108 * (gbar.transpose() * gbar))
T = arb_mat(N, 7)
for c_, col in enumerate(Tcols):
    for k_ in range(N):
        T[k_, c_] = col[k_]
dvec = arb_mat(N, 1)
for k_ in range(N):
    dvec[k_, 0] = theta[k_]
dd = (dvec.transpose() * dvec)[0, 0]

def maxabs(Mx):
    return amax(Mx[i, j].abs_upper() for i in range(Mx.nrows()) for j in range(Mx.ncols()))
HT, GT, Td = H * T, G * T, T.transpose() * dvec
ok_HT = all(HT[i, j].contains(0) for i in range(N) for j in range(7))
ok_GT = all(GT[i, j].contains(0) for i in range(N) for j in range(7))
ok_Td = all(Td[i, 0].contains(0) for i in range(7))

def gershgorin_pd(K):
    """Certify K (symmetric arb_mat) positive definite. Returns (ok, lower bound on lambda_min)."""
    Nn = K.nrows()
    Kf = np.array([[float(K[i, j].mid()) for j in range(Nn)] for i in range(Nn)])
    ev, Qf = np.linalg.eigh((Kf + Kf.T) / 2)
    Qa = arb_mat(Nn, Nn)
    for i in range(Nn):
        for j in range(Nn):
            Qa[i, j] = arb(float(Qf[i, j]))
    Mx = Qa.transpose() * K * Qa
    I = arb_mat(Nn, Nn)
    for i in range(Nn): I[i, i] = arb(1)
    QQ = Qa.transpose() * Qa - I
    fro = sum((QQ[i, j] * QQ[i, j] for i in range(Nn) for j in range(Nn)), arb(0)).sqrt()
    gl = None
    for i in range(Nn):
        off = sum((arb(Mx[i, j].abs_upper()) for j in range(Nn) if j != i), arb(0))
        gi = Mx[i, i] - off
        gl = gi if gl is None else gl.min(gi)
    ok = bool(gl > 0) and bool(fro < 1)
    lam = gl / (1 + fro)
    return ok, lam, float(ev[0]), fro

ok_T, lamT, _, _ = gershgorin_pd(T.transpose() * T)
Cinv = arb(100)
K = H + (2 * Cinv) * G + T * T.transpose() + (3 / dd) * (dvec * dvec.transpose())
for i in range(N):                       # exact symmetrisation of the enclosure (K is symmetric)
    for j in range(i + 1, N):
        z = K[i, j].union(K[j, i]); K[i, j] = z; K[j, i] = z
ok_K, lamK, evK, froK = gershgorin_pd(K)

lines = [
    f"precision bits: {flint.ctx.prec}",
    f"(1) margins: active = 1, inactive = 3/2 (balls): {ok_margin}; max radius {hi(rad_margin, 2, 'e')}",
    f"(2) KKT with uniform mu0 = 1/(9 kap) = {float(mu0.mid()):.12f}: residual balls contain 0: {ok_kkt}; max |.| upper {hi(rad_kkt, 2, 'e')}",
    f"(3) rank T = 7: T^T T PD certified {ok_T}, lambda_min(T^T T) >= {lo(lamT, 6)}; T^T d contains 0: {ok_Td}",
    f"(4) H T contains 0: {ok_HT} (max upper {hi(maxabs(HT), 2, 'e')}); G T contains 0: {ok_GT} (max upper {hi(maxabs(GT), 2, 'e')})",
    f"(5) augmented K_C (positivity on N_d) = K_C + TT^T + 3dd^T/|d|^2 (C = 1/100) PD certified: {ok_K}; "
    f"lambda_min(augmented K_C) >= {lo(lamK, 6)} (float min eig {evK:.6f}, ||Q^TQ-I||_F <= {hi(froK, 2, 'e')})",
    f"gamma(d) = 1/(54 sqrt 10) = {1/(54*np.sqrt(10)):.12e};  |d|^2 = 90 kap^2 = {float(dd.mid()):.12f}",
    f"runtime {time.time()-t0:.1f} s",
]
RUN.log("\n".join(lines))
for ok, why in ((ok_margin, "(1) margins are not 1 (active) / 3/2 (inactive)"),
                (ok_kkt, "(2) KKT residual ball does not contain 0"),
                (ok_T, "(3) T^T T not certified positive definite (rank T = 7)"),
                (ok_Td, "(3) T^T d ball does not contain 0"),
                (ok_HT, "(4) H T ball does not contain 0"),
                (ok_GT, "(4) G T ball does not contain 0"),
                (ok_K, "(5) augmented K_C not certified positive definite"),
                (lamK > 0, "(5) lower bound on lambda_min(augmented K_C) not positive")):
    RUN.require(ok, why)
RUN.success(f"CERTIFIED: (1)-(5) hold; lambda_min(K_C restricted to N_d) >= lambda_min(augmented K_C) >= {lo(lamK, 6)}")
