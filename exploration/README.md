# exploration/: floating-point exploration behind Appendix E, Appendix F.4 and the other numerical statements of the paper

> **This folder is floating-point exploration. It is not part of any proof.** Nothing in the proof of the main
> theorem, in the certificates (`../certificates/`), or in the Lean formalization depends on any script or output
> here. The numbers below are evidence only. The paper labels them "numerically" or "numerical observation"
> (Appendix E, "Numerical observations (evidence only)").

The paper is `../paper/o56.pdf` (source `../paper/o56.tex`); the section numbers below are those of that file. This
folder holds the scripts behind its float statements: Appendix E, App. F.4 ("The structure behind the computation"),
and every other sentence that says "numerically". It also holds
their outputs (`out_*.txt`), regenerated on 2026-12-06 by the commands below.

## Requirements

* Python 3.13 with `numpy` 2.5.3 and `scipy` 1.18.1. These are already in `../certificates/requirements.txt`.
* **Beyond `../certificates/requirements.txt`:** `sdp_tightness.py` needs `cvxpy` with the `clarabel` solver. The
  rerun used cvxpy 1.9.4 and clarabel 0.11.1. No other script needs anything extra, and no script here uses
  `python-flint`.

## Layout and paths

Run every command from this folder (`exploration/`). No script contains an absolute path.

| file | role |
|---|---|
| `family.py`, `rep.py` | The std-only family Φ(α, β, t) and the S₃ representation. They are copied from the project's phase-8 margin folder. The only change is that `family.py` imports `margin.py` from `../certificates/theorem-A/`. That `margin.py` is the same code as the original; it differs only in one docstring line. |
| `inclusion_test.py` | Its first part is `exec`'d by `aliasing.py` to define `Lp` and the active set. No paper statement uses its own output. |
| `aliasing.py` | Its first part is `exec`'d by `phase_lock.py`, `kernel_split.py`, `vphi.py`, `invariant_penalty.py`, `pencil*.py`. |
| `strata_points.py` | Evaluates m(p) (as in `strata.py`) at 30 points of the stratum "exactly one t_j different" and at 7 generic points; added during the 2026-12-07 revision to show that m is not constant on that stratum. |
| `strata.py`, `danger.py`, `kernel_split.py`, `vphi.py`, `phase_lock.py`, `invariant_penalty.py`, `pencil.py`, `pencil1z.py`, `pencil2.py` | True-model float probes, from the original exploration folder. Only the import-path line was changed. |
| `licq_svals.py` | **Added during curation.** No earlier script printed the singular values that Appendix E quotes. |
| `sdp_tightness.py` | **Added during curation.** It reproduces the ε₀ = 0.2 tightness numbers of Appendix B, which have no kept log. It imports `build_K`, `reduce` and `sos_sdp` from `../certificates/theorem-U/find_sos/`, builds the coefficients in memory, and **writes nothing** into `../certificates/`. |
| `structure/probe1.py` | λ_min of K̂(z) on a 72 × 72 torus grid, using `../../certificates/theorem-U/find_sos/build_K.py` (read only). |
| `prop-r-check/` | `check_reduction.py` with its libraries `adapted.py` and `extended.py`, from the project's phase-9 folder. This is the float cross-check of Prop. R. Only the import paths were changed: `margin.py` now comes from `../../certificates/theorem-A`, and `family.py` and `rep.py` from `..`. |

Use `python3 -I -B`: `-B` keeps Python from writing `__pycache__` into `../certificates/`. `sdp_tightness.py` is
run without `-I` so that a user-site cvxpy is found. The rerun used `OMP_NUM_THREADS=OPENBLAS_NUM_THREADS=2`, except
for `prop-r-check/check_reduction.py`, which sets one thread itself; see the note on it below. Rank and dimension
counts do not depend on the thread count. The digits of rounding-level quantities (≲1e-13) can, and they also depend
on the BLAS library and its build (OpenBLAS, MKL, …) and on the machine. Below, such values are given as the digits of
the committed outputs; where the paper quotes them, it gives a rounded value or an upper bound (for example
"≤ 2.1e-15" in #1, "about 5×10⁻¹⁴" in #3), not machine-independent digits. Exact counts (ranks, dimensions, numbers of
sections) and the values printed to 4–6 significant digits that are not at rounding level are what a rerun should
reproduce. A few statements in the table are exact arguments, not script outputs (#8, and the symmetry t_j ↦ t_j + π/2
in #16); they are marked as such.

Runtimes of the 2026-12-06 rerun, on a 4-core machine (times on other machines differ): every
script took ≤ 6 s, except `pencil2.py` (94 s), `structure/probe1.py` (29 s),
`prop-r-check/check_reduction.py` (13 s) and `sdp_tightness.py` (400 s, almost all of it the Clarabel solve).

## Mapping: paper statement → script → command → output → value

All commands are run from `exploration/`. "Out" is the output file. The paper's Γ is μ₀JᵀJ, as in the scripts (`Gt`).

| # | paper location | statement in the paper | script | command | out | value shown | matches |
|---|---|---|---|---|---|---|---|
| 1 | App. E.1 "Constraint qualification and kernel dimensions"; also §1.5 "The strategy" ("the usual constraint qualification fails (numerically)"), §2.6 "The margin problem and KKT points" (LICQ "fails in our examples"), §7.1 "The plan" ("LICQ fails (numerically)"), §8.2 "The torus action and the gauge" ("rank 99"), App. F.4 "Why S₃ is hard because it is small" ("LICQ fails numerically") | the 108 active gradients at θ⋆ have rank 99; nine singular values ≤ 2.1e-15; the next is 0.38; LICQ fails | `licq_svals.py` | `python3 -I -B licq_svals.py > out_licq_svals.txt` | `out_licq_svals.txt` | 108 of 180 active; rank 99; the 9 smallest singular values are ≤ 1.81e-15 in the committed output (rounding level: the digits depend on the BLAS build; a rerun on another machine gave ≤ 2.05e-15); the next is 0.3802 | yes. The rank 99 and the gap to 0.38 are what matters; the paper's "≤ 2.1e-15" is a rounded bound that covers both runs, not a machine-independent constant. |
| 2 | App. E.1 "Constraint qualification…"; §8.3 "Why uniformity is the difficulty" (the kernel "changes dimension along the family") | dim(N_p ∩ ker Γ(p)) = 74 at p = 0 and 69 at generic p | `kernel_split.py` (also `pencil.py`, last line) | `python3 -I -B kernel_split.py > out_kernel_split.txt` | `out_kernel_split.txt` | `dim W~=74` at three points with t = 0 (including p = 0); `dim W~=69` at generic t; `pencil.py`: `generic kernel rank … 74` | yes |
| 3 | App. E.1 "Constraint qualification…" | at 30 points, the true second-order constant of Prop. R minus the extended one was nonnegative (the script's 30 points are 28 random points of 𝕋⁷ and two points with t = 0: p#0 = 0, and p#1 with random (α, β) and t = 0; the seed is fixed, `default_rng(11)`): the two agree up to rounding (difference about 5×10⁻¹⁴) at the two points with t = 0, and elsewhere the true constant is larger by at least 0.05 | `prop-r-check/check_reduction.py` | `cd prop-r-check && python3 -I -B check_reduction.py > out_check_reduction.txt` | `prop-r-check/out_check_reduction.txt` | min(true − ext) = 5.667688540711424e-14 (one BLAS thread, the script's default). The minimum is attained on the t = 0 points p#0 and p#1, where the difference is at rounding level. At every other point the difference is ≥ 0.055. With 2 BLAS threads: 4.49e-14 | yes. The rounding-level difference (5.67e-14 with one thread, 4.49e-14 with two) depends on BLAS; the paper gives it as "about 5×10⁻¹⁴". (An earlier draft said "at least +6×10⁻¹⁴"; see the notes below.) |
| 4 | App. E.2 "The frequency-3 coefficients" (norms enclosed in ball arithmetic by the cross-check certificate `certify_ut_sos.py`; not used in any bound) | ‖Γ₀₀‖_F ≤ 223.86; ‖Re Γ₃₀‖_F = ‖Im Γ₃₀‖_F ≈ 32.87 (the same for Γ₀₃); ≈ 27.85 for Re and Im of Γ₃₃ and Γ₃,₋₃ | `../certificates/theorem-U/certify_ut_sos.py` (a certificate, not part of this folder) | `cd ../certificates/theorem-U && python3 -I -B certify_ut_sos.py --out <dir outside the repo>` | `../certificates/theorem-U/out_certify_ut_sos.txt` (also `out_certify_ut.txt`) | 223.857573…; 32.868872… (Re and Im, for both (3,0) and (0,3)); 27.850405… (Re and Im, for both (3,3) and (3,−3)) | yes. Rerun (99 s): the `G_(…)` lines are identical to the stored output, `CERTIFIED`. |
| 5 | App. E.2 "The frequency-3 coefficients" | the oscillating modes have rank 32 (pure) and 16 (mixed), with top singular values 2.1607 and 4 | `phase_lock.py` | `python3 -I -B phase_lock.py > out_phase_lock.txt` | `out_phase_lock.txt` | (1,0), (0,1): rank 32, top s.v. 2.1607; (1,1), (1,−1): rank 16, top s.v. 4 | yes. The script computes them in an orthonormal basis of the true-model normal space N_{θ⋆} (172-dim); the paper says "restricted to the normal space (ranks and singular values do not depend on the orthonormal basis)". |
| 6 | App. E.2 Observation "No phase locking"; §9.5 "Aliasing: why S₃ needs two angles" and App. F.4 "The structure behind the computation" (the frequency-3 coefficients are not small and cannot be made real by a common shift) | the oscillating coefficients cannot all be made real by a common shift of α, β; the mixed modes differ | `phase_lock.py` | as in #5 | `out_phase_lock.txt` | after the best shift, ‖Im A₁₁‖ = ‖Im A₁,₋₁‖ = 5.00 (of ‖A‖ = 7.071); ‖A₁₁ − A₁,₋₁‖ = 10.0; mode norms 7.616 / 7.071 | yes |
| 7 | App. F.4 "The structure behind the computation" (frequency-6 coefficients "vanish numerically"); §8.5 "The frame angles and the Fourier degree" ("numerically the frequency-6 coefficients vanish") | the Fourier support of Γ̃ is {0, ±3}²; the frequency-6 coefficients vanish | `aliasing.py` | `python3 -I -B aliasing.py > out_aliasing.txt` | `out_aliasing.txt` | on an 18 × 18 grid (frequencies up to ±9), the coefficients with norm > 1e-9 are exactly the 9 modes in {0, ±3}² | yes. The certified bound δ ≈ 1.9e-30 in the same sentence is certificate output: `../certificates/theorem-U/out_certify_lean_hyp.txt`, δ = 1.897e-30. |
| 8 | App. F.4 "The structure behind the computation" (D₃ vs O(2) invariant counts) | k = 2: 1, 1; 3: 1, 0; 4: 3, 3; 5: 5, 0; 6: 11, 10 | none (exact formula) | the formulas (2^k + 2(−1)^k)/6 and ½·C(k, k/2) | none | 1, 1, 3, 5, 11 and 1, 0, 3, 0, 10 | yes (exact arithmetic; no script) |
| 9 | App. E.3 "The averaged (continuous) model"; App. F.4, "What the numerics suggest" ("margin of about 1.13"); App. F.5 "Further directions", paragraph "Continuous compact groups" and Heuristic "The averaged model is continuous" ("λ_min → 1.128") | λ_min(H + cΓ̄) → 1.128 as c → ∞ | `aliasing.py` | as in #7 | `out_aliasing.txt` | 1.0324, 1.0940, 1.1176, 1.1246, 1.1271, 1.1280 at c = 10, …, 10⁴; `kernel_split.py`: λ_min(H on ker Γ̄) = 1.1281 | yes |
| 10 | App. E.3 "The averaged…"; App. F.4, "What the numerics suggest" ("instead of 0.23") | a worst case of about 0.37 for the true problem (on the stratum) | `strata.py`; `aliasing.py` | `python3 -I -B strata.py > out_strata.txt` | `out_strata.txt`, `out_aliasing.txt` | min m(p) = 0.372431 on t = 0; min over the 18² grid of λ_min(H + 200Γ̃) = 0.3714. The "0.23" of App. F.4 is the c = 2 constant 0.230946 of #18. | yes |
| 11 | App. E.3 "The averaged…" | dim ker Γ̄ = 52 on the stratum (47 at generic t); H restricted to V₀ has spectrum {1.128, 1.6, 2, 3.754, 4} | `kernel_split.py`; `vphi.py` | `python3 -I -B vphi.py > out_vphi.txt` | `out_kernel_split.txt`, `out_vphi.txt` | 52 / 47; spectrum [1.1281, 1.6, 2, 3.7542, 4] | yes |
| 12 | App. E.3 "The averaged…" | the crude bound Γ̃ ⪰ Γ̄ − Σ_k(\|E_k\| + \|E_k^*\|) gives "λ_min ≈ −3.4c" | `aliasing.py` | as in #7 | `out_aliasing.txt` | λ_min(H + c·G_low) = −32.15, −100.44, −339.48, −1022.44, −3412.79, −34145.92 at c = 10, 30, 100, 300, 10³, 10⁴, so **≈ −3.4c** | yes. (An earlier draft said −34c; see the notes below.) |
| 13 | App. E.3 "The averaged…" | ker Γ̃(φ) ∩ N = V₀ ⊕ V(φ), dim V(φ) = 22 everywhere tested; V(φ) ⊂ range Γ̄ (dim 120), the complement of the row span of the sampled gradients (dim 98) | `kernel_split.py`; `vphi.py` | as in #2, #11 | `out_kernel_split.txt`, `out_vphi.txt` | dim V = 22 at all 6 points (3 on the stratum, 3 at generic t); rank Γ̄ = 120 on the stratum; ‖V − P_range V‖ ≤ 2.7e-14. The 98 is not printed directly: it is 172 − 74, the rank of the sampled constraint rows on N. | yes (98 derived: 172 − 74 = 120 − 22) |
| 14 | App. E.3 "The averaged…" | principal angles up to 86°; λ_min(H restricted to V(φ)) between 0.64 and 0.81; ‖H(V₀, V)‖ ≈ 2.1 | `vphi.py` | as in #11 | `out_vphi.txt` | angles 86.4°, 60.0°, 85.0°; λ_min 0.6852, 0.8099, 0.6880, 0.6434; ‖H(K0,V)‖ 2.13–2.16 | yes |
| 15 | App. E.4 Observation "Strata" (table); App. F.4, "What the numerics suggest" (the essential coordinates are (α, β) on the stratum where all t_j coincide) | rank J_A / dim ker / m(p): all t_j equal → 99 / 81 / 0.372–0.465; one t_j different → 103 / 77 / varies, 0.477–0.581 (examples 0.531310, ≈0.5260, ≈0.4892); generic → 104 / 76 / 0.581322 at every point tested | `strata.py`; `strata_points.py` | as in #10; `python3 -I -B strata_points.py > out_strata_points.txt` | `out_strata.txt`, `out_strata_points.txt` | rk = 99 on every t-equal row, m from 0.372431 to 0.464729; `out_strata.txt` samples only t₀ at α = β = 0 (m = 0.531310 ×4); `out_strata_points.txt`: rk = 103 at all 30 one-different points, m from 0.477216 to 0.581322 (0.531310 for t₀ at α = β = 0, 0.525968 for t₁, 0.489213 at (α, β) = (1.1, 0.2) with t₀); rk = 104, m = 0.581322 at all 7 generic points; dim ker = 180 − rank | yes (0.464729 rounds to the paper's 0.465; 0.477216 and 0.581322 round to 0.477–0.581). |
| 16 | App. E.4 Observation "Strata" | a common shift of all t_j, and t_j ↦ t_j + π/2, are true symmetries | `strata.py` (partial) | as in #10 | `out_strata.txt` | row "all t_j equal random; a,b=0": m = 0.380726 = m(0) at 4 random common shifts | partially: the common shift is consistent; t_j ↦ t_j + π/2 is not tested by any script here (the paper gives an exact argument for it, not a computation) |
| 17 | App. E.4 Observation "Strata" (Schur reduction) | the reduction is to a 26-dim subspace at every point tested; the minimum is about 0.60–0.67 on the stratum and 0.813 at generic t; on the stratum the minimizer is about one third radial (at generic t the radial share is about 0.014) | `danger.py` | `python3 -I -B danger.py > out_danger.txt` | `out_danger.txt` | feasible dim 26 at all 6 points; min 0.608030, 0.627675, 0.600684, 0.673634 (stratum), 0.813321 (generic, 2 points); radial share 0.325–0.357 on the stratum, **0.014 at generic t** | yes |
| 18 | §8.7 "The finite certificate" ("about 0.23095, attained at the four points (3α, 3β) ∈ {0, π}²"); App. B.4 "How the factor Y was found, and tightness" ("about 0.230946 … all four points"); §1.5 "The strategy" ("within 5×10⁻⁴ of the numerically computed minimum") | grid minimum of λ_min(K̂(z)) ≈ 0.230946 at the four corners; 0.2305 is within 5e-4 of it | `structure/probe1.py` | `cd structure && python3 -I -B probe1.py > out_probe1.txt` | `structure/out_probe1.txt` | min 0.230945855 on a 72 × 72 grid, argmin set (s, t)/π = (0,0), (0,1), (1,0), (1,1); 0.230946 − 0.2305 = 4.46e-4 | yes |
| 19 | App. B.4 "How the factor Y was found, and tightness" | at ε₀ = 0.2 the SDP optimum matches the grid minimum of the reduced problem to 3e-7 ("numerically, bidegree (1,1) loses almost nothing") | `sdp_tightness.py` | `python3 -B sdp_tightness.py 0.2 96 CLARABEL > out_sdp_tightness.txt` | `out_sdp_tightness.txt` | grid (96²) min λ_min(S₀.₂) = 0.0483366 at (π, π); Clarabel t* = 0.0483363 (optimal, residual 3.1e-12); difference 2.8e-7 | yes (400 s run) |
| 20 | App. B.4 "How the factor Y was found…" (in the same paragraph as #19) | on the other 100 directions K̂ is constant with λ_min ≈ 1.062; 10 blocks of size 36–44 | `sdp_tightness.py` | as in #19 | `out_sdp_tightness.txt` | dim V = 102, dim W = 100, λ_min(D) = 1.0621; blocks [36, 44, 36, 36, 44, 44, 44, 44, 44, 36] | yes |
| 21 | App. E.5 Observation "The kernel bundle of the constraint pencil" | w³J̃(α) has degree 6; the Kronecker minimal indices are 0 (×56), 3 (×16), 6 (×2), total 74 | `pencil.py` | `python3 -I -B pencil.py > out_pencil.txt` | `out_pencil.txt` | α-support −3…3; the section counts for degree ≤ 0…6 are 56, 112, 168, 240, 312, 384, 458, which are exactly Σ max(0, M − ε_i + 1) for these indices; generic kernel 74 | yes |
| 22 | App. E.5 Observation "The kernel bundle…" | all sections are polynomials in z = w³ | `pencil1z.py` | `python3 -I -B pencil1z.py > out_pencil1z.txt` | `out_pencil1z.txt` | powers {0,3}: 128; {0,3,6}: 202 (the expected values for sections polynomial in z) | yes |
| 23 | App. E.5 Observation "The kernel bundle…" | the numbers of bivariate sections of bidegree ≤ (0,0), (0,1), (1,0), (1,1) are 52, 108, 108, 232 | `pencil2.py` | `python3 -I -B pencil2.py > out_pencil2.txt` | `out_pencil2.txt` | 52, 108, 108, 232 | yes. The script's "alpha only" lines (108, 164) and its "reconstruction error" line are not used by the paper. Its "expect" comments refer to the fixed-β counts of `pencil1z.py`; the reconstruction check uses the opposite Fourier sign convention, and since J̃ is real this does not change the counts. |
| 24 | App. E.6 Observation "Invariant penalties"; §9.5, after Proposition "No-go for invariant penalties" | at twelve sample points, dim(𝒲 ∩ N) = 145 of 172 and λ_min(H restricted to it) = −2 | `invariant_penalty.py` | `python3 -I -B invariant_penalty.py > out_invariant_penalty.txt` | `out_invariant_penalty.txt` | 145 of 172; −2.0000 | yes |
| 25 | Abstract; §1.2 Table 1; §1.6 "What this means for the MAIS program"; §8.12 Remark "Numerical context"; §11.4 Conjecture "Corrected Conjecture 5.6" | gradient-flow experiments: at widths 100 and 128 with λ ≤ 3e-3, all 1800 endpoints have b_sgn ≥ 0.503 and b_std ≥ 0.475, with Clopper–Pearson bounds 3.6% / 7.1%; at λ = 1e-2, τ = 0.1: 12/100 and 9/50 with b_sgn < 0.01 (of these 21, one collapsed to the zero network and the other 20 have one to four live neurons and 0.23 < b_std < 0.59), and 50/100 and 18/50 end with γ̄ < 0; at λ = 1e-2, τ = 1: all 150 runs have b_sgn ≥ 0.3; at m = 8, τ = 0.1: 10–13 (b_sgn < 0.3) and 5–11 (< 0.01) of 50; at τ = 1: 2–5; at m = 18, τ = 0.1: 2–3; at τ = 1: none for λ ≤ 3e-3 | `../numerics/phase8-o56-numerics/` (not part of this folder; see its README) | the grid: `bash run_grid.sh`, `bash run_extra.sh` (about 6 core-hours); the summary: `python3 -I analyze.py > results/summary.txt` | `../numerics/phase8-o56-numerics/results/summary.txt` | from the summary: 1800 endpoints; min b_sgn 0.503, min b_std 0.475; 0/100 [0, 0.036] and 0/50 [0, 0.071]; 12/100 and 9/50; m = 8, τ = 0.1: 10, 10, 12, 13 and 5, 6, 7, 11; τ = 1: 2, 3, 3, 5; m = 18, τ = 0.1: 2, 2, 2, 3; τ = 1: 0, 0, 0, 0 | yes against the stored summary; **not rerun** (the grid takes about 6 core-hours). The λ = 1e-2 details (the collapsed run, live-neuron counts, b_std range, the counts with γ̄ < 0) are read from the per-run records `results/cell_m{100,128}_tau{0.1,1}_lam0.01.jsonl` (fields `status`, `finish.b_sgn`, `finish.b_std`, `finish.n_live`, `finish.gamma`; the collapsed run has `status` = `died`). The Remark gives the folder as `numerics/phase8-o56-numerics`. |

## Notes on the mismatches (all corrected in the paper)

The curation found these discrepancies; the paper (`paper/o56.tex`, Appendix E) was corrected accordingly.

* **#12** The paper said "λ_min ≈ −34c"; the script gives about −3.41c. Now "λ_min ≈ −3.4c".
* **#3** The paper said "at least +6×10⁻¹⁴, with equality at t = 0". The minimum difference, 5.67e-14 (4.49e-14 with
  two BLAS threads), is attained at the two t = 0 points, where the constants agree up to rounding; elsewhere the
  difference is at least 0.055. The paper now says exactly this.
* **#17** "The minimizer is about one third radial" holds on the stratum (0.33); at generic t the radial share is
  0.014. The paper now states both.
* **#5** The values come from an orthonormal basis of the true-model normal space, not "coordinates adapted to the
  ℤ₁₀ symmetry"; ranks and singular values are basis-independent. The paper's wording is corrected.
* **#16** The symmetry t_j ↦ t_j + π/2 is not computed by any script; the paper now gives the exact argument.
* **#15** 0.464729 is now rounded to 0.465 in the paper.
* **#25** The data path is now `numerics/phase8-o56-numerics` in the paper.

## What was not copied

These items from the original exploration folder support no statement in the paper, or are covered by
`../certificates/theorem-U/find_sos/`:

* `c1-sos/`, the SOS search and its 4 MB factor files and Gram `.npz` files. The pipeline that the paper relies on is
  in `../certificates/theorem-U/find_sos/`.
* `algebraic/`, which identifies λ_min as an algebraic number of degree 81. The paper does not state this.
* `lattice/`, `structure/probe2.py`, `structure/probe3.py`, `frame1d.py`, `isotypic.py`, `sosc_test.py`. The last of
  these does not run: it uses an undefined name `NUM`.
