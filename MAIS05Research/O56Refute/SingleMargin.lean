module

public import MAIS05Research.O56Refute.RadialMono

/-!
# O56 refutation: equality in radial monotonicity for a single margin (paper, capture section)

The paper's example *Equality for a single margin* (after `lem:L2`): if there were only one margin
`q`, then `Z = e^{−q}` and `S(rφ) = q(φ)` would be constant in `r`, and equality holds in
`lem:L2`, because there is a single `x_J` and `x_J = Z`.

The example is hypothetical (the actual problem has `|𝒦| = n²(n − 1) ≥ 4` margins), so we
formalize it for an arbitrary cubic-homogeneous function `q : E → ℝ` on a real inner product
space, with the single-margin loss `ℒ = log(1 + e^{−q})`, `Z = e^ℒ − 1` and
`S = −log Z / ‖θ‖³`, exactly as in the definitions of `zeta` and `smoothedMargin`:

* `singleMarginZeta_eq`: `Z = e^{−q}`;
* `singleMarginS_smul`: `S(rφ) = q(φ)` for `‖φ‖ = 1`, `r > 0` (constant in `r`);
* `singleMargin_radial_eq`: equality in `lem:L2`,
  `e^{ℒ(θ)} (−Dℒ(θ)θ) = 3 Z log(1/Z) = −3 Z log Z`;
* `radial_mono_alg_singleton_eq`: equality in the algebraic form `radial_mono_alg` of `lem:L2`
  when the index set is a singleton with one exponential (`x_J = Z`).

`margin_isCubicHomogeneous` shows that every margin `q_k` of the quadratic network satisfies the
hypotheses, so the example applies to each `q_k` taken alone.
-/

@[expose] public noncomputable section

open Filter Topology

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

section SingleMargin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The loss `ℒ = log(1 + e^{−q})` when there is a single margin `q`. -/
def singleMarginLoss (q : E → ℝ) (θ : E) : ℝ := Real.log (1 + Real.exp (-q θ))

/-- `Z = e^{ℒ} − 1` for the single-margin loss. -/
def singleMarginZeta (q : E → ℝ) (θ : E) : ℝ := Real.exp (singleMarginLoss q θ) - 1

/-- The smoothed margin `S = −log Z / ‖θ‖³` for the single-margin loss. -/
def singleMarginS (q : E → ℝ) (θ : E) : ℝ := -Real.log (singleMarginZeta q θ) / ‖θ‖ ^ 3

/-- **Example (Equality for a single margin), first claim:** `Z = e^{−q}`. -/
theorem singleMarginZeta_eq (q : E → ℝ) (θ : E) : singleMarginZeta q θ = Real.exp (-q θ) := by
  rw [singleMarginZeta, singleMarginLoss, Real.exp_log (by positivity)]
  ring

/-- **Example (Equality for a single margin), second claim:** if `q` is homogeneous of degree `3`
(for positive scalars), then `S(rφ) = q(φ)` for every unit vector `φ` and every `r > 0`; in
particular `r ↦ S(rφ)` is constant. -/
theorem singleMarginS_smul {q : E → ℝ} (hq : ∀ s : ℝ, 0 < s → ∀ θ, q (s • θ) = s ^ 3 * q θ)
    {φ : E} (hφ : ‖φ‖ = 1) {r : ℝ} (hr : 0 < r) : singleMarginS q (r • φ) = q φ := by
  rw [singleMarginS, singleMarginZeta_eq, Real.log_exp, neg_neg, hq r hr, norm_smul,
    Real.norm_eq_abs, abs_of_pos hr, hφ, mul_one]
  field_simp

/-- Euler's identity `Dq(θ)θ = 3 q(θ)` for a function that is homogeneous of degree `3` for
positive scalars and differentiable at `θ`. Used for the example *Equality for a single margin*. -/
lemma fderiv_self_of_cubicHom {q : E → ℝ} (hq : ∀ s : ℝ, 0 < s → ∀ θ, q (s • θ) = s ^ 3 * q θ)
    {θ : E} (hd : DifferentiableAt ℝ q θ) : fderiv ℝ q θ θ = 3 * q θ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ q (s • θ)) (fderiv ℝ q θ θ) 1 := by
    have := (one_smul ℝ θ).symm ▸ hd.hasFDerivAt
    have := this.comp_hasDerivAt (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).smul_const θ)
    simpa [Function.comp_def] using this
  have h2 : HasDerivAt (fun s : ℝ ↦ q (s • θ)) (3 * q θ) 1 := by
    have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 * q θ) (3 * q θ) 1 := by
      simpa using (hasDerivAt_pow 3 (1 : ℝ)).mul_const (q θ)
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds one_pos] with s hs
    exact hq s hs θ
  exact h1.unique h2

/-- **Example (Equality for a single margin), third claim: equality in `lem:L2`.** For a single
cubic-homogeneous margin `q`, differentiable at `θ`,
`e^{ℒ(θ)} (−Dℒ(θ)θ) = 3 Z log(1/Z)`, i.e. the inequality of `lem:L2` (`radial_mono`) is an
equality. -/
theorem singleMargin_radial_eq {q : E → ℝ} (hq : ∀ s : ℝ, 0 < s → ∀ θ, q (s • θ) = s ^ 3 * q θ)
    {θ : E} (hd : DifferentiableAt ℝ q θ) :
    Real.exp (singleMarginLoss q θ) * -(fderiv ℝ (singleMarginLoss q) θ θ)
      = 3 * singleMarginZeta q θ * Real.log (1 / singleMarginZeta q θ) := by
  have hpos : (1 : ℝ) + Real.exp (-q θ) ≠ 0 := by positivity
  have hL : HasFDerivAt (singleMarginLoss q)
      (-((1 + Real.exp (-q θ))⁻¹ • Real.exp (-q θ) • fderiv ℝ q θ)) θ := by
    have e : singleMarginLoss q = fun x ↦ Real.log (1 + Real.exp (-q x)) := rfl
    have := ((hd.hasFDerivAt.neg.exp).const_add 1).log hpos
    rw [e]
    simpa [Function.comp_def] using this
  rw [hL.fderiv, singleMarginZeta_eq, one_div, Real.log_inv, Real.log_exp, singleMarginLoss,
    Real.exp_log (by positivity)]
  simp only [neg_apply, smul_apply, smul_eq_mul, fderiv_self_of_cubicHom hq hd]
  field_simp

/-- The same equality in the form of `radial_mono`: `−3 Z log Z = e^{ℒ} (−Dℒ(θ)θ)`.
Used for the example *Equality for a single margin*. -/
theorem singleMargin_radial_eq' {q : E → ℝ} (hq : ∀ s : ℝ, 0 < s → ∀ θ, q (s • θ) = s ^ 3 * q θ)
    {θ : E} (hd : DifferentiableAt ℝ q θ) :
    -3 * singleMarginZeta q θ * Real.log (singleMarginZeta q θ)
      = Real.exp (singleMarginLoss q θ) * -(fderiv ℝ (singleMarginLoss q) θ θ) := by
  rw [singleMargin_radial_eq hq hd, one_div, Real.log_inv]
  ring

end SingleMargin

/-- **Example (Equality for a single margin), the reason:** with a single exponential
`x_J = e^{−q} = Z`, the algebraic form `radial_mono_alg` of `lem:L2` is an equality. -/
theorem radial_mono_alg_singleton_eq {ι : Type*} (i : ι) (q : ℝ) :
    -((∏ _j ∈ ({i} : Finset ι), (1 + Real.exp (-q))) - 1) *
        Real.log ((∏ _j ∈ ({i} : Finset ι), (1 + Real.exp (-q))) - 1)
      = (∏ _j ∈ ({i} : Finset ι), (1 + Real.exp (-q))) *
          ∑ _j ∈ ({i} : Finset ι), q * Real.exp (-q) / (1 + Real.exp (-q)) := by
  simp only [Finset.prod_singleton, Finset.sum_singleton, add_sub_cancel_left, Real.log_exp]
  field_simp

variable {G : Type} [Group G] [Fintype G] {m : ℕ}

/-- Every margin `q_k` of the quadratic network is cubic-homogeneous and differentiable, so the
single-margin example applies to each `q_k` taken alone. -/
theorem margin_isCubicHomogeneous (p : G × G) (c : G) :
    (∀ s : ℝ, 0 < s → ∀ θ : Param G m, margin (s • θ) p c = s ^ 3 * margin θ p c) ∧
      Differentiable ℝ fun θ : Param G m ↦ margin θ p c := by
  refine ⟨fun s _ θ ↦ margin_smul s θ p c, ?_⟩
  have h := (contDiff_logitVec (G := G) (m := m) (n := 1)).differentiable one_ne_zero
  have h1 : ∀ x, Differentiable ℝ fun θ : Param G m ↦ logitVec θ x := fun x ↦
    (differentiable_apply x).comp h
  exact (h1 _).sub (h1 _)

end O56

end MAIS05
