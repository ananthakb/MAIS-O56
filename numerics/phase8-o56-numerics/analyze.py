"""Summarize results/cell_*.jsonl.  Run: python3 -I analyze.py > results/summary.txt
Values are taken at the finished endpoint ('finish') for resolved and unresolved runs; died runs have
theta -> 0 and b = 0 by the A5 beta = 0 convention.  Confidence intervals: Clopper-Pearson 95%."""
import sys, os, json, glob
import numpy as np
from scipy.stats import beta as Beta, spearmanr

here = os.path.dirname(os.path.abspath(__file__))
EPS = [0.3, 0.2, 0.1, 0.05, 0.01]


def cp(k, n, a=0.05):
    lo = 0.0 if k == 0 else Beta.ppf(a / 2, k, n - k + 1)
    hi = 1.0 if k == n else Beta.ppf(1 - a / 2, k + 1, n - k)
    return lo, hi


def load():
    cells = {}
    for fn in glob.glob(os.path.join(here, "results", "cell_*.jsonl")):
        for l in open(fn):
            r = json.loads(l)
            cells.setdefault((r["m"], r["tau"], r["lam"]), []).append(r)
    return cells


def vals(r):
    if r["status"] == "died":
        return 0.0, 0.0
    e = r["finish"]
    return e["b_sgn"], e["b_std"]


def q(a):
    return " ".join(f"{v:.3f}" for v in np.quantile(a, [0, 0.05, 0.25, 0.5, 0.75, 0.95, 1]))


def main():
    cells = load()
    keys = sorted(cells, key=lambda k: (k[0] < 100, k[0], -k[1], -k[2]))
    print("# O56 numerics summary (evidence only).  Quantiles listed: min q05 q25 median q75 q95 max\n")
    allrows = []
    for k in keys:
        R = sorted(cells[k], key=lambda r: r["seed"])
        n = len(R)
        st = {s: sum(r["status"] == s for r in R) for s in ("resolved", "unresolved", "died", "solver-fail")}
        B = np.array([vals(r) for r in R])
        bs, bt = B[:, 0], B[:, 1]
        mn = np.minimum(bs, bt)
        alive = [r for r in R if r["status"] != "died"]
        rt = np.array([r["runtime_s"] for r in R])
        print(f"## m={k[0]} tau={k[1]:g} lam={k[2]:g}: n={n} {st}  seeds {R[0]['seed']}..{R[-1]['seed']}  "
              f"runtime/run median {np.median(rt):.1f}s max {rt.max():.1f}s; K used: "
              f"{dict(zip(*np.unique([r['K'] for r in R], return_counts=True)))}")
        print(f"  b_sgn          : {q(bs)}")
        print(f"  b_std          : {q(bt)}")
        print(f"  min(b_sgn,b_std): {q(mn)}")
        for nm, a in (("b_sgn", bs), ("b_std", bt), ("min", mn)):
            s = "  P(%-5s < eps): " % nm
            for e in EPS:
                c = int((a < e).sum()); lo, hi = cp(c, n)
                s += f" eps={e:g}: {c}/{n} [{lo:.3f},{hi:.3f}]"
            print(s)
        print(f"  exact zeros (b < 1e-8): sgn {int((bs < 1e-8).sum())}, std {int((bt < 1e-8).sum())} "
              f"(died: {st['died']})")
        if alive:
            F = [r["finish"] for r in alive]
            print(f"  live neurons     : {q(np.array([f['n_live'] for f in F]))}; "
                  f"mean #sgn-pure {np.mean([f['n_sgn'] for f in F]):.2f}, #std-pure {np.mean([f['n_std'] for f in F]):.2f}, "
                  f"#mixed {np.mean([f['n_mixed'] for f in F]):.2f} (delta=0.05); runs with a mixed neuron: "
                  f"{sum(f['n_mixed'] > 0 for f in F)}; runs with 0 sgn-pure neurons: {sum(f['n_sgn'] == 0 for f in F)}")
            print(f"  ||theta||        : {q(np.array([f['norm'] for f in F]))}")
            print(f"  loss L           : {q(np.array([f['L'] for f in F]))}")
            print(f"  gamma=margin/|th|^3: {' '.join(f'{v:.3e}' for v in np.quantile([f['gamma'] for f in F], [0, .5, 1]))} (min med max)")
            print(f"  |grad| finish    : max {max(f['grad'] for f in F):.1e}; flow-end |grad| max "
                  f"{max(r['flow']['grad'] for r in alive):.1e}; finish rel. move max {max(r['finish_move'] for r in alive):.1e}; "
                  f"max |db| flow->finish {max(max(abs(r['finish']['b_sgn']-r['flow']['b_sgn']), abs(r['finish']['b_std']-r['flow']['b_std'])) for r in alive):.1e}")
            hm = np.array([r.get("hess_min_live", np.nan) for r in alive])
            print(f"  live-Hessian min eig: min {np.nanmin(hm):.2e}, #<=0: {int((hm <= 0).sum())}")
            fr = [np.array(f["live_sgn_frac"]) for f in F]
            ns10 = np.array([(a >= 0.9).sum() for a in fr]); nt10 = np.array([(a <= 0.1).sum() for a in fr])
            nm10 = np.array([len(a) for a in fr]) - ns10 - nt10
            imp = [min(x, 1 - x) for a in fr for x in a]
            print(f"  purity delta=0.1 : mean #sgn {ns10.mean():.2f}, #std {nt10.mean():.2f}, #mixed {nm10.mean():.2f}; "
                  f"runs with 0 sgn-pure: {int((ns10 == 0).sum())}, with 0 std-pure: {int((nt10 == 0).sum())}; "
                  f"neuron impurity min(f_sgn,1-f_sgn): median {np.median(imp):.3f}, max {max(imp):.3f}")
        print()
        allrows.append((k, bs, bt, n))
    # lambda trends
    print("# lambda trend per (m, tau): Spearman(log lam, b_sgn) over all runs; medians and P(b_sgn<0.3) per lam")
    for m in sorted({k[0] for k in cells}):
        for tau in sorted({k[1] for k in cells if k[0] == m}, reverse=True):
            ks = sorted([k for k in cells if k[0] == m and k[1] == tau], key=lambda k: -k[2])
            if len(ks) < 2:
                continue
            xs, ys = [], []
            line = f"m={m} tau={tau:g}: "
            for k in ks:
                b = np.array([vals(r)[0] for r in cells[k]])
                xs += [np.log10(k[2])] * len(b); ys += list(b)
                line += f" lam={k[2]:g}: med {np.median(b):.3f}, min {b.min():.3f}, #<0.3 {int((b < .3).sum())}/{len(b)};"
            rho, p = spearmanr(xs, ys)
            print(line + f"  Spearman rho={rho:.3f} (p={p:.2g})")


def md_table():
    """Compact markdown table for the note: python3 -I analyze.py --md"""
    cells = load()
    keys = sorted(cells, key=lambda k: (k[0] < 100, k[0], -k[1], -k[2]))
    print("| m | τ | λ | n | died | b_sgn q05 / med / min | b_std q05 / med / min | P(b_sgn<0.3) [95% CI] | P(b_sgn<0.01) | P(b_std<0.3) | P(min<0.3) | live med (sgn/std) | γ med |")
    print("|---|---|---|---|---|---|---|---|---|---|---|---|---|")
    for k in keys:
        R = cells[k]; n = len(R)
        B = np.array([vals(r) for r in R]); bs, bt = B[:, 0], B[:, 1]; mn = np.minimum(bs, bt)
        died = sum(r["status"] == "died" for r in R)
        F = [r["finish"] for r in R if r["status"] != "died"]
        c3 = int((bs < .3).sum()); lo, hi = cp(c3, n)
        live = f"{np.median([f['n_live'] for f in F]):.0f} ({np.mean([sum(a >= .9 for a in f['live_sgn_frac']) for f in F]):.2f}/{np.mean([sum(a <= .1 for a in f['live_sgn_frac']) for f in F]):.2f})" if F else "-"
        gm = f"{np.median([f['gamma'] for f in F]):.2e}" if F else "-"
        print(f"| {k[0]} | {k[1]:g} | {k[2]:g} | {n} | {died} | {np.quantile(bs, .05):.3f} / {np.median(bs):.3f} / {bs.min():.3g} | "
              f"{np.quantile(bt, .05):.3f} / {np.median(bt):.3f} / {bt.min():.3g} | {c3}/{n} [{lo:.3f}, {hi:.3f}] | "
              f"{int((bs < .01).sum())}/{n} | {int((bt < .3).sum())}/{n} | {int((mn < .3).sum())}/{n} | {live} | {gm} |")


if __name__ == "__main__":
    if "--md" in sys.argv:
        md_table()
    else:
        main()
