"""Gram-matrix SOS search for the reduced, symmetry-adapted polynomial S(z) (see reduce.py).

    S(z) - t I = Psi(z)^* Q Psi(z),   Psi(z) = [z1^a z2^b I]_{(a,b) in M},  M = {0..da} x {0..db},   Q >= 0,

with Q block diagonal over the 10 total charges c (reduce.py, (R2)).  Coefficient of z^e in Psi^* Q Psi is
sum_{q - p = e} Q_{p,q}.  Objective: maximize t (mode "maxt"), or with t fixed maximize the smallest eigenvalue
delta of Q (mode "center", for a robust interior point that survives rounding).
Usage: python3 -I sos_sdp.py eps0 da db [maxt|center t] [solver]
"""
import os, sys, time, json
os.environ.setdefault("OMP_NUM_THREADS", "2"); os.environ.setdefault("OPENBLAS_NUM_THREADS", "2")
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import scipy.sparse as sp
import cvxpy as cp
import reduce as RD

HERE = os.path.dirname(os.path.abspath(__file__))


def charge(q):
    return (3 * q[0] + 9 * q[1]) % 10


def setup(eps0, da, db):
    Kc, Nb = RD.load()
    V, Wc, _ = RD.schur_split(Kc)
    Sc, B, Dm = RD.reduced(Kc, eps0, V, Wc)
    Ub, ch = RD.sym_basis(V, Nb)
    C, leak = RD.to_sym(Sc, Ub, ch)
    d = len(ch)
    M = [(a, b) for a in range(da + 1) for b in range(db + 1)]
    blocks = {c: [] for c in range(10)}
    for qi, q in enumerate(M):
        for i in range(d):
            blocks[(ch[i] + charge(q)) % 10].append((qi, i))
    return dict(Kc=Kc, Nb=Nb, V=V, Wc=Wc, Sc=Sc, B=B, Dm=Dm, Ub=Ub, ch=ch, C=C, d=d, M=M, blocks=blocks, eps0=eps0)


def gram_maps(P):
    """For each difference e (first nonzero coordinate > 0, or e = 0) and each block c, a sparse selection matrix
    mapping vec(X_c) (column-major, as cvxpy) to the vector of constrained entries of coefficient e.
    Constrained entries: (i,j) with ch_i - ch_j = charge(e) mod 10 (all others are identically 0); for e = 0 only i <= j."""
    M, d, ch, blocks = P["M"], P["d"], P["ch"], P["blocks"]
    diffs = sorted({(q[0] - p[0], q[1] - p[1]) for p in M for q in M})
    pos = [e for e in diffs if e > (0, 0) or e == (0, 0)]
    maps = {}
    for e in pos:
        ent = [(i, j) for i in range(d) for j in range(d)
               if (ch[i] - ch[j] - charge(e)) % 10 == 0 and (e != (0, 0) or i <= j)]
        eidx = {ij: k for k, ij in enumerate(ent)}
        mats = {}
        for c, rows in blocks.items():
            n = len(rows)
            ri, ci = [], []
            for a, (pi, i) in enumerate(rows):
                p = M[pi]
                for b, (qi, j) in enumerate(rows):
                    q = M[qi]
                    if (q[0] - p[0], q[1] - p[1]) == e and (i, j) in eidx:
                        ri.append(eidx[(i, j)]); ci.append(b * n + a)       # column-major vec index of X[a,b]
            if ri:
                mats[c] = sp.csr_matrix((np.ones(len(ri)), (ri, ci)), shape=(len(ent), n * n))
        maps[e] = (ent, mats)
    return maps


def target(P, e, ent):
    m, n = e
    if abs(m) <= 1 and abs(n) <= 1:
        T = P["C"][m + 1, n + 1]
        return np.array([T[i, j] for (i, j) in ent])
    return np.zeros(len(ent), complex)


def solve(P, mode="maxt", tfix=0.0, solver="CLARABEL", verbose=False):
    maps = gram_maps(P)
    X = {c: cp.Variable((len(r), len(r)), hermitian=True) for c, r in P["blocks"].items() if len(r)}
    t = cp.Variable() if mode == "maxt" else tfix
    delta = cp.Variable() if mode == "center" else 0.0
    cons = []
    for c in X:
        n = X[c].shape[0]
        cons.append(X[c] - delta * np.eye(n) >> 0 if mode == "center" else X[c] >> 0)
    for e, (ent, mats) in maps.items():
        expr = sum(mats[c] @ cp.vec(X[c], order="F") for c in mats)
        tg = target(P, e, ent)
        if e == (0, 0):
            diag = np.array([1.0 if i == j else 0.0 for (i, j) in ent])
            cons.append(expr == tg - t * diag)
        else:
            cons.append(expr == tg)
    obj = cp.Maximize(t if mode == "maxt" else delta)
    if mode == "center":
        cons.append(delta <= 1.0)
    prob = cp.Problem(obj, cons)
    t0 = time.time()
    kw = dict(max_iter=200) if solver == "CLARABEL" else {}
    prob.solve(solver=solver, verbose=verbose, **kw)
    print("  cvxpy compile time %.1fs, solver time %.1fs" % (prob.compilation_time or 0, prob.solver_stats.solve_time or 0))
    tt = time.time() - t0
    Xv = {c: X[c].value for c in X}
    return prob, Xv, (t.value if mode == "maxt" else tfix), (delta.value if mode == "center" else None), tt


def residual(P, Xv, t):
    """max abs entry of (Gram expansion) - (S - tI), over all coefficients, in the symmetric basis."""
    M, d, blocks = P["M"], P["d"], P["blocks"]
    coef = {}
    for c, rows in blocks.items():
        if not len(rows):
            continue
        Xc = Xv[c]
        for a, (pi, i) in enumerate(rows):
            for b, (qi, j) in enumerate(rows):
                e = (M[qi][0] - M[pi][0], M[qi][1] - M[pi][1])
                coef.setdefault(e, np.zeros((d, d), complex))[i, j] += Xc[a, b]
    r = 0.0
    for e, A in coef.items():
        Tg = np.zeros((d, d), complex)
        if abs(e[0]) <= 1 and abs(e[1]) <= 1:
            Tg = P["C"][e[0] + 1, e[1] + 1] - (t * np.eye(d) if e == (0, 0) else 0)
        r = max(r, np.abs(A - Tg).max())
    return r


if __name__ == "__main__":
    eps0 = float(sys.argv[1]); da = int(sys.argv[2]); db = int(sys.argv[3])
    mode = sys.argv[4] if len(sys.argv) > 4 else "maxt"
    tfix = float(sys.argv[5]) if mode == "center" else 0.0
    solver = sys.argv[-1] if sys.argv[-1] in ("CLARABEL", "SCS") else "CLARABEL"
    P = setup(eps0, da, db)
    sizes = [len(r) for r in P["blocks"].values()]
    print(f"eps0 = {eps0}, monomials {P['M']}, d = {P['d']}, Gram size {sum(sizes)} complex, blocks {sizes}")
    prob, Xv, t, delta, tt = solve(P, mode, tfix, solver)
    print(f"solver {solver}: status {prob.status}, value {prob.value}, time {tt:.1f}s")
    if Xv[0] is not None:
        mins = [np.linalg.eigvalsh(Xv[c]).min() for c in Xv]
        print(f"t = {t}, delta = {delta}, min eig of blocks = {min(mins):.3e}, max abs residual = {residual(P, Xv, t):.2e}")
        np.savez(os.path.join(HERE, f"gram_eps{eps0}_d{da}{db}_{mode}.npz"), eps0=eps0, da=da, db=db, t=t,
                 **{f"X{c}": Xv[c] for c in Xv})
