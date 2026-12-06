"""Float cross-check of Prop. R (reduction to the extended model): for random p in T^7,
lambda_min(K(p)|N_p) of the TRUE model (computed directly from margin.py / family.py, no extended machinery)
is >= lambda_min(K_ext(alpha,beta)|N_ext), with K = H + c J^T J (c = 2), and the same for SOSC (c = infinity).
Seed 11, 30 points.  Usage: python3 -I check_reduction.py"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from extended import *
from scipy.linalg import null_space
sys.path.insert(0, __import__("os").path.normpath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)), "..")))
import family
c = 2.0
mu = np.where(ACT, MU0, 0.0)


def true_vals(p):
    d = family.point(p[0], p[1], p[2:]); J = MM.jac(d)[ACT]; J = J - J.mean(0)
    H = 2 * np.eye(180) - MM.hess_comb(d, mu)
    Nb = null_space(np.vstack([d[None], family.tangent(p[0], p[1], p[2:]).T]))
    lam = np.linalg.eigvalsh(Nb.T @ (H + c * J.T @ J) @ Nb).min()
    Kn = Nb @ null_space(J @ Nb, rcond=1e-9)
    return lam, np.linalg.eigvalsh(Kn.T @ H @ Kn).min(), Kn.shape[1]


def ext_vals(al, be):
    x, J, H = ext_operators(al, be)
    Nb = null_space(np.vstack([x[None], ext_tangent(al, be).T]))
    lam = np.linalg.eigvalsh(Nb.T @ (H + c * J.T @ J) @ Nb).min()
    Kn = Nb @ null_space(J @ Nb, rcond=1e-9)
    return lam, np.linalg.eigvalsh(Kn.T @ H @ Kn).min()


def main():
    rng = np.random.default_rng(11)
    worst = 1e9
    for k in range(30):
        p = np.zeros(7) if k == 0 else rng.uniform(0, 2 * np.pi, 7)
        if k == 1: p[2:] = 0.0                     # t = 0 slice
        lt, st, dk = true_vals(p); le, se = ext_vals(p[0], p[1])
        worst = min(worst, lt - le, st - se)
        print(f"p#{k}: true lam_min(K)={lt:.5f} ext={le:.5f} | true SOSC={st:.5f} (dim ker {dk}) ext={se:.5f}")
    print("min over points of (true - ext), both for K and SOSC:", worst, "(must be >= -1e-9)")


if __name__ == "__main__":
    main()
