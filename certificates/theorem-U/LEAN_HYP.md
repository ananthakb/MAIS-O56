# Checking the Lean hypothesis `SOSCert`

`python3 -I certify_lean_hyp.py` checks the finite hypothesis `MAIS05.O56.SOSCert Y ε₀ η δ`
(`MAIS05Research/O56Refute/Certificate.lean`) in arb ball arithmetic. It mirrors the Lean definitions
term by term in `leanmodel.py`. The hypothesis has three parts:

1. `Σ_{e ∈ box} SOS.frob (resid (khatOf Kfam) Y ε₀ e) ≤ η`
2. `epsE Kfam ≤ δ`
3. `0 < ε₀ − η − δ`

The trusted computation does not use `extarb.py` or `ucoeffs.py`. They appear only in logged cross-checks.

Reference run (`out_certify_lean_hyp.txt`, 128 bits, about 140 s):

| quantity | value |
|---|---|
| ε₀ | the binary float 0.2305 = 8304637712871195/2⁵⁵ |
| η | 5.142e−12 (≥ 5.1417e−12 = Σ_e frob(resid e)) |
| δ | 1.897e−30 (≥ epsE Kfam) |
| ε₀ − η − δ | ≥ 0.230499999994858… |

With the decimal ε₀ = 461/2000 the numbers are the same to the digits shown.

## The data `Y`

`Y q = F[MON.index q] · P`. Here:

* `F` is the array in `sos_factors_eps0.2305.npz`: shape 4 × 516 × 210, complex float64, read as exact
  dyadic rationals. So `ρ = Fin 516`.
* `MON = [(0,0), (0,1), (1,0), (1,1)] = (q.1, q.2)`. This matches `SOS.qmon z q = z₁^{q.1} z₂^{q.2}` and
  `qdiff p q = q − p`.
* `P[σ(p), p] = 1` is the permutation matrix from Lean coordinates to the coordinates `F` is stored in
  (those of `extarb.py`).

With the `ExtIdx` enumeration below, σ is the identity. The script derives σ from the two conventions and
does not assume it. Several facts support it:

* Both models use neuron `i = 2j + s` (`pairIdx = finProdFinEquiv.symm`, `finProdFinEquiv (j, s) = s + 2j`).
* Both use the slot order u, v, w, and put ε_j after the 180 original coordinates.
* Both order S₃ as `margin.S3()` does: tuples `(g 0, g 1, g 2)`, with the identity first, then the rest
  in lexicographic order.
* `extarb.MUL[a, b]` is `a ∘ b`, which matches `Equiv.Perm.mul_apply`. The script checks this.
* `rho` is the same formula in both models: `Σ_k ebas i (g k) ebas j k`.

The numbers confirm it: x₀, all T_k, the frame matrices and four K samples agree with
`Pᵀ(extarb)P` to within ~1e−34 (cross-checks a and b). No sign flips or other orthogonal maps are needed.

## `ExtIdx` enumeration

* `Sum.inl (i, k, g) ↦ 18 i + 6 k + pos(g)` (i < 10; k = 0, 1, 2 for u, v, w)
* `Sum.inr (j, g) ↦ 180 + 6 j + pos(g)` (j < 5)
* S₃ = `Equiv.Perm (Fin 3)` is written as `(g 0, g 1, g 2)` and ordered 012, 021, 102, 120, 201, 210.

All statements in `SOSCert` are sums over `ExtIdx`, so the order does not matter. It only fixes how `Y`
is read.

## Lean name → Python

| Lean (file) | Python (`leanmodel.py` unless noted) |
|---|---|
| `S3 = Equiv.Perm (Fin 3)`, `*`, `⁻¹`, `IsSwap` (Agenda) | `S3`, `pmul` (`(g*h) x = g (h x)`), `pinv`, `is_swap` (`∃ x ≠ y, g = swap x y`) |
| `ebas`, `rho`, `ev`, `bil`, `frob` (2×2 Frobenius inner product) (Family) | `EBAS`, `rho`, `ev`, `bil`, `frobF` |
| `κ = 5^(-1/3)`, `pvec`, `rvec`, `qvec`, `tIdx`, `pairIdx`, `famUVW`, `fam`, `Afam` (Family) | `KAPPA`, `pvec`, `rvec`, `qvec`, `tIdx`, `pairIdx`, `famUVW`, `fam`, `Afam` (checked: card 108, equal to extarb's active rows) |
| `ExtIdx`, `extEmb`, `nIdx`, `uE vE wE eE zE` (ExtModel §1–2) | `EXT_IDX`/`POS`, `extEmb`, `nIdx`, `uE vE wE eE zE` |
| `ptri`, `pairTri`, `logitExt`, `D1ext`, `D2ext`, `D2bil` (§3) | same names |
| `marginExt`, `marginD1Ext`, `marginD2Ext`, `marginD2Bil`, `QformExt`, `cD1Ext`, `QbilExt` (§4), with `A.card` and `2 * inner h k` | same names |
| `rotM`, `stdMat`, `slotLR`, `frameA`, `frameB`, `frameSlot`, `frameF` (§5–6) | same names |
| `frameMap α β` (§6) | `frame_matrix(α, β)`: column q is `frameF α β e_q`. By the definition of `frameF` it is supported on the slot of q and equals `frameSlot α β k δ_h` there. Cross-check: literal `frameF h` = `L h` on a random h. |
| `x₀E = extEmb (fam 0)`, `famDir`, `Tvec k = extEmb (famDir 0 (single k 1))` (§8–9) | `x0E`, `famDir`, `Tvec` |
| `μ₀ = 1/(9κ)`, `augE`, `Qmat`, `Kfam` (Certificate §4) | `MU0`, `augE`, `qbil_matrix` + `Kfam_sample` (see below) |
| `samplePt`, `dft2`, `dft2Mat` (TrigPoly) | `LM.samplePt`; DFT in `certify_lean_hyp.py`: `(1/13²) Σ_{a,b} K(2πa/13, 2πb/13) e^{−i(k·2πa/13 + l·2πb/13)}` (k ↔ α) |
| `cfMat`, `khatOf`, `affIdx`, `offIdx`, `epsE` (FourierSOS) | `CF_[(k, l)]` as a (Re, Im) pair, `CF_[(3e₁, 3e₂)]`, `AFF`, `OFF` (160 pairs), `delta` |
| `SOS.box`, `qdiff`, `resid`, `SOS.frob` (complex, `√Σ‖a_ij‖²`) (SOSLemma) | `BOX`, `(q0−p0, q1−p1)`, the residual loop, `frob_cplx` / `sqrt_up` |

### `Qmat`

`Qmat_{ij} = QbilExt μ₀ μ₀ Afam (L x₀E) (L e_i) (L e_j)`. Since `L = frameMap α β` is linear, this equals
`(Lᵀ Q L)_{ij}`, where `Q_{pq} = QbilExt(L x₀E; e_p, e_q)`.

`qbil_matrix` reads Q off the same Python functions, called with symbolic arguments `h = SymVec('h')`,
`k = SymVec('k')`. Their coordinates are formal variables, and the values are polynomials with arb
coefficients (`Poly`). This gives:

* `inner h k`, giving the matrix `Inner`;
* `Σ_A marginD2Bil θ h k`, giving the matrix `B`;
* the linear forms `cD1Ext A θ h x`, giving the rows of `Cm`.

Then `Q = 2·Inner − 2μ₀ B + (2μ₀/C) CmᵀCm`, with `C = μ₀`. The matrix product `CmᵀCm` is the only
rewriting: it is the matrix of `Σ_x ℓ_x(h) ℓ_x(k)`.

Cross-check (d) evaluates `QbilExt` and `QformExt` directly on random numeric vectors and compares them
with `hᵀQk` and `hᵀQh`.

## Interval rigour

* Every quantity is an arb ball that contains the exact value.
* `η` and `δ` are upper endpoints of the computed sums of Frobenius norms. A ball around a sum of squares
  may reach below 0, so `sqrt_up` takes the square root of the upper endpoint.
* `m₀` is the lower endpoint of `ε₀ − η − δ`.
* The decimal witnesses for η and δ are rounded outward (`certkit.hi`). Condition (3) is checked again
  for them in exact rational arithmetic.

## Cross-checks

These are logged and not used in the bound. Reference values:

* **(a)** At samples (0,0), (1,2), (5,11) and (12,7), `max |Kfam − Pᵀ(H̃ + 2G̃ + T₀T₀ᵀ + 3x₀x₀ᵀ/|x₀|²)P|`
  is at most 3.2e−34, and every ball contains 0. The parts compare as follows:

  | part | max discrepancy |
  |---|---|
  | frame matrices | ≤ 4e−37 |
  | Hessian part `Lᵀ(2I − 2μ₀B(Lx₀))L` vs `H̃` | ≤ 1e−35 |
  | penalty part `(Cm L)ᵀ(Cm L)` vs `G̃` | ≤ 1.5e−34 |

  So the Lean Hessian term, evaluated at `L x₀`, is frame-invariant, as `extarb` assumes. In character
  form, `Σ_A margin` weighs `f(a,b,c)` by `ν(abc⁻¹) = sgn + χ_std`, and that weighting is invariant
  under `A ↦ R_α A R_βᵀ`.
* **(b)** `|x₀E − Pᵀx0| ≤ 1.9e−37`, `|Tvec k − PᵀT0_k| ≤ 2.2e−37`.
* **(c)** All 169 samples are symmetric: `|K − Kᵀ| ≤ 4e−34`, and every ball contains 0. This check is
  required: the script fails if it does not hold.
* **(d)** Checks of the formulas on random points:
  * the cubic expansion of `logitExt` (exact, 216 triples, t ∈ {1/2, 1, 3}) and `marginExt_add`;
  * `D2bil(h,h) = D2ext` and symmetry of `D2bil`;
  * `logitExt = Σ_j pairTri`;
  * float central differences;
  * `QbilExt`/`QformExt` vs the matrix Q, and literal `frameF` vs `L`.
* **(e)** Prop. F′ (Proposition 8.3, "Fourier degree", of `paper/o56.pdf`): at an off-grid point, Kfam equals `Σ_{|k|,|l|≤6} e^{i(kα+lβ)} cfMat(k,l)` to within
  2e−32. This means no aliasing from degrees above 6.

All 160 off-affine DFT coefficients are pure rounding noise: the largest single Frobenius bound is
1.2e−32. That is why δ ≈ 1.9e−30.
