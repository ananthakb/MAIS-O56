"""Extended pair model (float).  Each pair j gets an extra w-type function eps_j in R^6 ("off-diagonal" of the
pair's 2x2 symmetric w-matrix W_j = [[w1, eps/sqrt2],[eps/sqrt2, w2]]):
    f_ext(a,b,c) = sum_i z_i(a,b)^2 w_i(c) + sum_j sqrt2 z_{j,1}(a,b) z_{j,2}(a,b) eps_j(c),  z_i = u_i(a) + v_i(b).
The pair-mixing rotation (u,v of the two neurons rotated by t, W -> O W O^T) is an exact orthogonal symmetry of
f_ext and of the norm; the true model is the slice eps = 0, and in mixing coordinates the true model at angle t_j
is the slice of the extended model at t_j = 0 on which (delta_j, eps_j) lies on the line of angle 2 t_j
(delta = (w1 - w2)/sqrt2).  Hence SOSC_ext(alpha, beta) > 0  =>  SOSC(alpha, beta, t) > 0 for all t."""
from adapted import *
NE = 180 + 30


def split_ext(x):
    th = x[:180].reshape(10, 3, 6); ep = x[180:].reshape(5, 6)
    return th[:, 0], th[:, 1], th[:, 2], ep


def fext(x):
    u, v, w, ep = split_ext(x)
    z = u[:, :, None] + v[:, None, :]                     # i a b
    f = np.einsum("iab,ic->abc", z ** 2, w)
    f += np.sqrt(2) * np.einsum("jab,jc->abc", z[0::2] * z[1::2], ep)
    return f


def jac_fext(x):
    u, v, w, ep = split_ext(x)
    n = 6
    z = u[:, :, None] + v[:, None, :]
    J = np.zeros((n, n, n, NE))
    for i in range(10):
        j, k = divmod(i, 2); partner = 2 * j + (1 - k)
        # d/d z_i of f: 2 z_i w_i(c) + sqrt2 z_partner eps_j(c)
        dz = 2 * z[i][:, :, None] * w[i][None, None, :] + np.sqrt(2) * z[partner][:, :, None] * ep[j][None, None, :]
        for g in range(n):
            J[g, :, :, i * 18 + g] += dz[g]                # u_i(g): a = g
            J[:, g, :, i * 18 + 6 + g] += dz[:, g]         # v_i(g): b = g
            J[:, :, g, i * 18 + 12 + g] += z[i] ** 2
    for j in range(5):
        for g in range(n):
            J[:, :, g, 180 + j * 6 + g] += np.sqrt(2) * z[2 * j] * z[2 * j + 1]
    return J.reshape(n ** 3, NE)


NU = (MM.D.T @ np.where(ACT, 1.0, 0.0))                 # nu = D^T 1_A on the 216 cube


def hess_Fext(x, h=1e-4):
    """Hessian of F^ = mu0 <nu, f_ext> by central differences of the exact gradient (cubic => exact up to rounding)."""
    g = lambda y: MU0 * (NU @ jac_fext(y))
    Hm = np.zeros((NE, NE))
    for k in range(NE):
        e_ = np.zeros(NE); e_[k] = h
        Hm[:, k] = (g(x + e_) - g(x - e_)) / (2 * h)
    return (Hm + Hm.T) / 2


def ext_point(alpha, beta):
    x = np.zeros(NE); x[:180] = point(np.array([alpha, beta, 0, 0, 0, 0, 0.0])); return x


def ext_tangent(alpha, beta):
    sys.path.insert(0, __import__("os").path.normpath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)), ".."))); import family
    T = family.tangent(alpha, beta, (0, 0, 0, 0, 0))
    return np.vstack([T, np.zeros((30, 7))])


def ext_operators(alpha, beta):
    x = ext_point(alpha, beta)
    J = Mc @ jac_fext(x)
    H = 2 * np.eye(NE) - hess_Fext(x)
    return x, J, H


def Lext(alpha, beta):
    """Frame rotation on the extended space: std parts A -> R_a A, B -> B R_b^T, C -> R_a C R_b^T, E -> R_a E R_b^T."""
    R = lambda a: np.array([[np.cos(a), -np.sin(a)], [np.sin(a), np.cos(a)]])
    Ra, Rb = R(alpha), R(beta)
    def act(vec, Lm, Rm):
        A = np.einsum("g,gij->ij", vec, RHO) / 3.0
        return vec - np.einsum("ij,gij->g", A, RHO) + np.einsum("ij,gij->g", Lm @ A @ Rm.T, RHO)
    Lm = np.zeros((NE, NE))
    for k in range(NE):
        x = np.zeros(NE); x[k] = 1; y = x.copy()
        th = y[:180].reshape(10, 3, 6); ep = y[180:].reshape(5, 6)
        for i in range(10):
            th[i, 0] = act(th[i, 0], Ra, np.eye(2)); th[i, 1] = act(th[i, 1], np.eye(2), Rb); th[i, 2] = act(th[i, 2], Ra, Rb)
        for j in range(5):
            ep[j] = act(ep[j], Ra, Rb)
        Lm[:, k] = np.concatenate([th.ravel(), ep.ravel()])
    return Lm


def Jpull(alpha, beta):
    return Mc @ jac_fext(ext_point(alpha, beta)) @ Lext(alpha, beta)
