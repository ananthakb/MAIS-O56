# Phase 8, `o56-numerics`: gradient-flow endpoints for O56 (S₃, x², Euclidean decay, λ → 0)

Evidence only, never proof. Written by the Phase 8 `o56-numerics` worker, 2026-12-05. (The project's internal
research note and graph fragment for this phase are not part of this repository; the data, scripts and summaries
below are complete.)

Requirements: `numpy` 2.5.3, `scipy` 1.18.1 (Python 3.13). `check_grad.py` also imports the
independent implementation `../phase5-certify/model.py` (included), which needs `python-flint`; it fails with a
nonzero exit status if that comparison cannot run. Run everything from this folder with `python3 -I`.
Hardware: 4 cores, 15 GB; every script uses at most 4 worker processes with BLAS threads set to 1.

## Setting (exactly MAIS-A5 `def:arch`, `def:ensemble`)

* `G = S₃`, `σ = x²`, `f(a,b)(c) = Σ_i (u_i(a)+v_i(b))² w_i(c)`, untied embeddings, no bias.
* `L_λ = |G|⁻² Σ_{a,b} CE + λ‖θ‖²` (Euclidean, no ½), full multiplication table.
* `θ(0)` with i.i.d. `N(0, τ²)` coordinates; gradient flow `θ' = −∇L_λ`.
* Observables: `b_sgn`, `b_std` as in `def:keyset` (centred logits against `ψ_ρ(a,b,c) = χ_ρ(abc⁻¹)`;
  β = 0 convention when the logits vanish); purity as in `def:purity` (centred energy, isotypic projection;
  on `ℝ^{S₃}`, `Π_sgn y = ⟨y, sgn⟩ sgn / 6` and `Π_std y° = y° − Π_sgn y°`).

## Files

| File | Command | What it does |
|---|---|---|
| `s3model.py` | library | Vectorized exact loss, gradient, Hessian-vector product; `class_weights` (b_sgn, b_std), `neuron_stats` (norm, centred energy, sgn fraction of the centred energy), `margin` |
| `check_grad.py` | `python3 -I check_grad.py` (<5 s) | Gradient and Hessian-vector product vs central finite differences (m = 2, 7, 100), and vs the independent loop implementation `../phase5-certify/model.py` (loss and gradient agree to 1e-15, Hv to 4e-15) |
| `run_cell.py` | `python3 -I run_cell.py m tau lam seed_lo seed_hi 4 800` | One grid cell: flow + finish + observables, one JSON line per seed in `results/cell_m{m}_tau{tau}_lam{lam}.jsonl` |
| `run_grid.sh` | `bash run_grid.sh > results/grid.log 2>&1` | The main grid (m ∈ {100, 128, 8, 18}, τ ∈ {1, 0.1}, λ ∈ {1e-2, 3e-3, 1e-3, 3e-4, 1e-4}, then λ = 3e-5 for m ≥ 100), seeds 0–49. Stops at the first failure (`set -euo pipefail`) and prints `GRID DONE` only after checking that all 44 cell files exist with at least 50 records |
| `run_extra.sh` | `bash run_extra.sh > results/extra.log 2>&1` | λ = 1e-5 for m ≥ 100; seeds 50–99 for m = 100 at every λ; the three audits; the three continuations (seed ranges as archived). Stops at the first failure and prints `EXTRA DONE` only after checking every expected cell, audit and continuation file |
| `analyze.py` | `python3 -I analyze.py > results/summary.txt` | Per-cell quantiles, P(b < ε) with Clopper–Pearson 95% intervals, exact zeros, neuron counts and purity, ‖θ‖, L, γ, gradient norms, Hessian check, λ trend |
| `audit_integration.py` | `python3 -I audit_integration.py m tau lam lo hi` | (A) DOP853 at rtol 1e-11 / atol 1e-13 with the same protocol; (B) the RK45 flow alone to t = 1600/λ; (C) the finish of (B); all compared with the grid record |
| `continuation.py` | `python3 -I continuation.py m tau lam0 lo hi` (run: `100 1 3e-5 0 8`, `100 0.1 3e-5 0 4`, `8 0.1 1e-4 6 10`) | Follows grid endpoints along their local-minimum branch to λ = 1e-5 … 1e-12 (not gradient flow from initialization; see the note) |

## Protocol (per seed)

* **Initialization.** `θ(0) = τ · Z`, with `Z = numpy.random.default_rng([8056, m, seed]).normal(size=18m)`
  (`PCG64`). The same `Z` is used for every (τ, λ): common random numbers along the τ and λ axes.
  So cells with the same m are **not independent** of each other; cells with different m are.
* **Flow.** `scipy.integrate.solve_ivp(method="RK45", rtol=1e-8, atol=1e-10)` on the exact gradient, in
  chunks ending at `t = K/λ`, `K ∈ {20, 50, 100, 200, 400, 800}`. If `‖θ‖ < 1e-4` at a chunk end the run
  is `died` (the origin is a strict local minimum of `L_λ`; `b = 0` by the β = 0 convention).
* **Finish.** After each chunk, L-BFGS-B (gtol 1e-12, ftol 1e-16, maxcor 30) from the flow point. The finish
  is accepted (`resolved`) if it stays in the same basin: relative move `< 1e-2`, `|Δb_sgn|, |Δb_std| < 1e-3`,
  the same number of live neurons. Otherwise the flow continues. A run that reaches K = 800 without acceptance
  is `unresolved`; its finish values are still recorded. In all 52 unresolved runs of the archive the live-neuron count of the
  finish matched the flow endpoint; in 50 of them `|Δb_sgn|, |Δb_std| < 5e-4` and only the move test failed. Two
  runs differ more: `cell_m128_tau1_lam0.0003.jsonl` line 48 (seed 29: `|Δb_sgn| = 0.0211`, `|Δb_std| = 0.0145`,
  relative move 0.360) and `cell_m128_tau1_lam0.01.jsonl` line 50 (seed 46: `|Δb_sgn| = 0.0016`, `|Δb_std| = 0.0057`,
  relative move 0.209). The largest class-weight change over all unresolved runs is 0.0211.
* **Recorded:** b_sgn, b_std (flow end and finish); died; live neurons (`‖θ_i‖ > 1e-3 · max_j ‖θ_j‖`);
  per live neuron its norm and sgn fraction `f_sgn = ‖Π_sgn θ_i°‖² / E_i`; counts of sgn-pure / std-pure /
  mixed neurons at δ = 0.05 (and δ = 0.1 in `analyze.py`); loss; ‖θ‖; normalized margin
  `γ = min_{(a,b), c≠ab}[f(ab) − f(c)] / ‖θ‖³`; gradient norm (flow end and finish); smallest Hessian
  eigenvalues of the live-neuron sub-network (dense, from Hv); K used; nfev; runtime; the live parameters.

## Results

`results/summary.txt` (full per-cell table), `results/summary_table.md` (`python3 -I analyze.py --md`),
`results/audit_*.txt`, `results/continuation_*.txt`,
`results/grid.log`, `results/extra.log`.
Runtimes: grid runs median 2.8 s, max 168 s (5.95 core-hours for 3100 runs); a 50-seed cell takes 0.3–5 min
on 4 cores. Audits: 2–9 min per seed (the t = 1600/λ pure flow dominates). Continuation: several minutes per
seed (flows of length 20/λ down to λ = 1e-12).

Incident: the first continuation run (20 seeds) was killed by the memory limit because `solve_ivp` stored every
step of the very long flows; `continuation.py` now passes `t_eval=[T]` and was rerun with 8 seeds at τ = 1 and 4 at τ = 0.1 (see the
footer of `run_extra.sh`). No grid or audit result was affected (their flows are short enough; the audit's
pure-flow leg completed).

The archived `results/extra.log` is from that run of an earlier version of `run_extra.sh` (without failure checks), and
it ends with `Terminated`, not `EXTRA DONE`. Before it was killed, that run completed the four λ = 1e-5 cells at
m = 100 and 128 (seeds 0–49) and the 14 cells of seeds 50–99 at m = 100; all 18 cells are logged. It then wrote
the three `results/audit_*.txt` files (their output goes to those files, not to the log; on the original machine their
timestamps lie between the last logged cell and the end of the log). Each audit file is complete, with its eight seeds and
its three summary lines. The two m = 100
`results/continuation_*.txt` files come from the later reruns with 8 and 4 seeds, and
`results/continuation_m8_tau0.1_lam0.0001.txt` (seeds 6–9) from a separate run; none of the three is from the logged
run. The current `run_extra.sh` performs all of these steps with the archived seed ranges; it has not been rerun as a
whole.
