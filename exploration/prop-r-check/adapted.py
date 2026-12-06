"""Adapted per-neuron orthonormal coordinates at a family point Phi(p) (float library).

Neuron i = (j, q), q in {q_j, q_j^perp}: P = e(alpha + j pi/5), Q = q, R = e(beta + 3 j pi/5).
Per neuron 18 orthonormal coordinates, order
  u: [triv, sgn, phi_{P Q}, phi_{P Q'}, phi_{P' Q}, phi_{P' Q'}]
  v: [triv, sgn, phi_{Q R}, phi_{Q R'}, phi_{Q' R}, phi_{Q' R'}]
  w: [triv, sgn, phi_{P R}, phi_{P R'}, phi_{P' R}, phi_{P' R'}]
with phi_{xy}(g) = x^T rho(g) y / sqrt(3), triv = 1/sqrt6, sgn = s/sqrt6, x' = J x (rotation by +90 deg).
L_p maps the adapted basis at d onto the adapted basis at Phi(p), so pulled-back operators
(G~(p) = L_p^T G(p) L_p) are represented by B(p)^T G(p) B(p)."""
import os, sys
os.environ.setdefault("OMP_NUM_THREADS", "1"); os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
sys.path.insert(0, __import__("os").path.normpath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)), "..")))
import numpy as np
sys.path.insert(0, os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "certificates", "theorem-A")))  # margin.py
from margin import S3, Margin
from rep import std_rep

els, mul, inv, sgn, chistd = S3()
RHO = std_rep(els)
KAP = 5.0 ** (-1 / 3)
MU0 = 1 / (9 * KAP)
MM = Margin(mul, 10)
e = lambda t: np.array([np.cos(t), np.sin(t)])
Jr = lambda x: np.array([-x[1], x[0]])
phi = lambda x, y: np.einsum("i,gij,j->g", x, RHO, y) / np.sqrt(3)
ONE = np.ones(6) / np.sqrt(6); SG = sgn / np.sqrt(6)


def frames(p):
    al, be, t = p[0], p[1], p[2:]
    out = []
    for j in range(5):
        P = e(al + j * np.pi / 5); R = e(be + 3 * j * np.pi / 5)
        for Q in (e(t[j]), e(t[j] + np.pi / 2)):
            out.append((P, Q, R))
    return out


def basis(p):
    """180 x 180 orthonormal adapted basis at Phi(p) (columns)."""
    B = np.zeros((180, 180))
    for i, (P, Q, R) in enumerate(frames(p)):
        for blk, (X, Y) in enumerate(((P, Q), (Q, R), (P, R))):
            cols = [ONE, SG, phi(X, Y), phi(X, Jr(Y)), phi(Jr(X), Y), phi(Jr(X), Jr(Y))]
            for c, vec in enumerate(cols):
                B[i * 18 + blk * 6:i * 18 + blk * 6 + 6, i * 18 + blk * 6 + c] = vec
    return B


def point(p):
    x = np.zeros(180)
    for i, (P, Q, R) in enumerate(frames(p)):
        for blk, (X, Y) in enumerate(((P, Q), (Q, R), (P, R))):
            x[i * 18 + blk * 6:i * 18 + blk * 6 + 6] = KAP * np.sqrt(3) * phi(X, Y)
    return x


ACT = MM.margins(point(np.zeros(7))) < 1 + 1e-9
DA = MM.D[ACT]                                  # 108 x 216
Mc = DA - DA.mean(0)                            # centred active-margin map
LAM = np.sqrt(3) * KAP


def Jad(p):
    """Centred active margin Jacobian in adapted coordinates (108 x 180)."""
    return Mc @ MM.jac_f(point(p)) @ basis(p)


def Gad(p):
    J = Jad(p); return J.T @ J


def h_neuron():
    """H = 2I - Hess F per neuron in adapted coordinates (18 x 18), from the hand computation."""
    h = 2 * np.eye(18)
    # std coords: u std = 2..5 (PQ,PQ',P'Q,P'Q'), v std = 8..11 (QR,QR',Q'R,Q'R'), w std = 14..17 (PR,PR',P'R,P'R')
    # Hess tr(abc^T) at a=b=c=lam E11 (frames): edges a11-b11, a11-c11, b11-c11, a12-b21, a21-c21, b12-c12
    A = np.zeros((18, 18))
    for x, y in ((2, 8), (2, 14), (8, 14), (3, 10), (4, 16), (9, 15)):
        A[x, y] = A[y, x] = 1
    return h - 2 * A                            # Hess F = 18 kap mu0 * lam/lam ... = 2 * adjacency


H_AD = np.kron(np.eye(10), h_neuron())


ROWS = MM.rows[ACT]          # 108 x 4: (a, b, ab, c)


def neuron_J(P, Q, R):
    """Centred active-margin image (108 x 18) of the 18 adapted coordinates of the neuron with frame (P,Q,R)."""
    u = KAP * np.sqrt(3) * phi(P, Q); v = KAP * np.sqrt(3) * phi(Q, R); w = KAP * np.sqrt(3) * phi(P, R)
    cu = [ONE, SG, phi(P, Q), phi(P, Jr(Q)), phi(Jr(P), Q), phi(Jr(P), Jr(Q))]
    cv = [ONE, SG, phi(Q, R), phi(Q, Jr(R)), phi(Jr(Q), R), phi(Jr(Q), Jr(R))]
    cw = [ONE, SG, phi(P, R), phi(P, Jr(R)), phi(Jr(P), R), phi(Jr(P), Jr(R))]
    a, b, y, c = ROWS.T
    z = u[a] + v[b]
    out = np.zeros((108, 18))
    for k in range(6):
        out[:, k] = 2 * z * cu[k][a] * (w[y] - w[c])
        out[:, 6 + k] = 2 * z * cv[k][b] * (w[y] - w[c])
        out[:, 12 + k] = z ** 2 * (cw[k][y] - cw[k][c])
    return out - out.mean(0)


def Jfast(p):
    return np.hstack([neuron_J(*fr) for fr in frames(p)])


def mixing(t):
    """Orthogonal 180x180 map M_t: in pair j mix (u_q, u_qperp) and (v_q, v_qperp) by rotation t_j; w untouched.
    M_t Phi(alpha, beta, 0) = Phi(alpha, beta, t)."""
    Mx = np.eye(180)
    for j in range(5):
        c, s = np.cos(t[j]), np.sin(t[j])
        for blk in (0, 1):
            for g in range(6):
                i1 = (2 * j) * 18 + blk * 6 + g; i2 = (2 * j + 1) * 18 + blk * 6 + g
                Mx[i1, i1] = c; Mx[i1, i2] = s; Mx[i2, i1] = -s; Mx[i2, i2] = c
    return Mx


def basis_mix(p):
    p0 = np.array([p[0], p[1], 0, 0, 0, 0, 0.0])
    return mixing(p[2:]) @ basis(p0)


def Hfull(x):
    return 2 * np.eye(180) - MM.hess_comb(x, np.where(ACT, MU0, 0.0))
