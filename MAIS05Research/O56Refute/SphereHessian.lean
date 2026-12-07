module

public import MAIS05Research.O56Refute.Expansion

/-!
# Great circles and the Riemannian Hessian on a round sphere

Mathlib has no Riemannian Hessian and no exponential map for the round sphere, so we use the
standard characterization: for a function `F` defined near the sphere `S = {‖·‖ = ‖x‖}` and a
tangent vector `ν ⊥ x`, the Riemannian Hessian quadratic form is the second derivative of `F`
along the geodesic of `S` with initial point `x` and initial velocity `ν`,
`Hess_S F(x)[ν, ν] = (F ∘ γ)''(0)`. The geodesics of a round sphere are the great circles

  `γ(t) = cos(ω t) x + (‖x‖/‖ν‖) sin(ω t) ν`,  `ω = ‖ν‖ / ‖x‖`,

(`greatCircle`). We prove that `γ` stays on the sphere, `γ(0) = x`, `γ'(0) = ν`, and
`γ'' = −ω² γ`, so its acceleration is normal to the sphere (the geodesic equation for a
hypersurface of Euclidean space). `sphereHess F x ν := (F ∘ γ)''(0)` is the Hessian quadratic
form; `sphereHess_eq` recovers the classical extrinsic formula
`Hess_S F(x)[ν,ν] = D²F(x)[ν,ν] − (‖ν‖²/‖x‖²) DF(x) x` for `C²` functions.
-/

@[expose] public noncomputable section

open Set Filter Topology Metric

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The angular speed `ω = ‖ν‖ / ‖x‖` of the great circle through `x` with velocity `ν`. -/
def gcRate (x ν : E) : ℝ := ‖ν‖ / ‖x‖

/-- The great circle `γ(t) = cos(ωt) x + (‖x‖/‖ν‖) sin(ωt) ν` through `x` with initial velocity
`ν` (for `ν ⊥ x`): the geodesic of the sphere of radius `‖x‖`. For `ν = 0` it is constant. -/
def greatCircle (x ν : E) (t : ℝ) : E :=
  Real.cos (t * gcRate x ν) • x + (‖x‖ / ‖ν‖ * Real.sin (t * gcRate x ν)) • ν

/-- The velocity of `greatCircle`. -/
def greatCircleVel (x ν : E) (t : ℝ) : E :=
  (-(gcRate x ν * Real.sin (t * gcRate x ν))) • x
    + (‖x‖ / ‖ν‖ * (gcRate x ν * Real.cos (t * gcRate x ν))) • ν

/-- **The Riemannian Hessian quadratic form** `Hess_S F(x)[ν, ν]` of `F` on the round sphere of
radius `‖x‖` centred at `0`, at `x`, in the tangent direction `ν ⊥ x`: the second derivative of
`F` along the great circle (geodesic) through `x` with initial velocity `ν`. -/
def sphereHess (F : E → ℝ) (x ν : E) : ℝ :=
  deriv (deriv fun t ↦ F (greatCircle x ν t)) 0

@[simp] lemma greatCircle_zero (x ν : E) : greatCircle x ν 0 = x := by
  simp [greatCircle]

/-- Auxiliary lemma for `lem:23` (Second variation of `F_C`) and `lem:4U` (Compact Morse–Bott). -/
lemma hasDerivAt_greatCircle (x ν : E) (t : ℝ) :
    HasDerivAt (greatCircle x ν) (greatCircleVel x ν t) t := by
  set ω := gcRate x ν
  have hc : HasDerivAt (fun t ↦ Real.cos (t * ω)) (-(ω * Real.sin (t * ω))) t :=
    ((hasDerivAt_mul_const ω).cos).congr_deriv (by ring)
  have hs : HasDerivAt (fun t ↦ ‖x‖ / ‖ν‖ * Real.sin (t * ω))
      (‖x‖ / ‖ν‖ * (ω * Real.cos (t * ω))) t :=
    (((hasDerivAt_mul_const ω).sin).const_mul (‖x‖ / ‖ν‖)).congr_deriv (by ring)
  exact (hc.smul_const x).add (hs.smul_const ν)

/-- Auxiliary lemma for `lem:23` (Second variation of `F_C`) and `lem:4U` (Compact Morse–Bott). -/
lemma hasDerivAt_greatCircleVel (x ν : E) (t : ℝ) :
    HasDerivAt (greatCircleVel x ν) ((-gcRate x ν ^ 2) • greatCircle x ν t) t := by
  set ω := gcRate x ν
  have hc : HasDerivAt (fun t ↦ -(ω * Real.sin (t * ω))) (-(ω ^ 2 * Real.cos (t * ω))) t :=
    ((((hasDerivAt_mul_const ω).sin).const_mul ω).neg).congr_deriv (by ring)
  have hs : HasDerivAt (fun t ↦ ‖x‖ / ‖ν‖ * (ω * Real.cos (t * ω)))
      (‖x‖ / ‖ν‖ * (-(ω ^ 2 * Real.sin (t * ω)))) t :=
    ((((hasDerivAt_mul_const ω).cos).const_mul ω).const_mul (‖x‖ / ‖ν‖)).congr_deriv (by ring)
  refine ((hc.smul_const x).add (hs.smul_const ν)).congr_deriv ?_
  simp only [greatCircle, smul_add, smul_smul]
  congr 1 <;> congr 1 <;> ring

/-- Auxiliary lemma for `lem:23` (Second variation of `F_C`) and `lem:4U` (Compact Morse–Bott). -/
lemma greatCircleVel_zero {x : E} (hx : x ≠ 0) (ν : E) : greatCircleVel x ν 0 = ν := by
  rcases eq_or_ne ν 0 with rfl | hν
  · simp [greatCircleVel]
  · have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    have hν' : ‖ν‖ ≠ 0 := norm_ne_zero_iff.2 hν
    simp only [greatCircleVel, zero_mul, Real.sin_zero, mul_zero, neg_zero, zero_smul,
      Real.cos_zero, mul_one, zero_add, gcRate]
    rw [show ‖x‖ / ‖ν‖ * (‖ν‖ / ‖x‖) = 1 by field_simp, one_smul]

/-- The great circle stays on the sphere of radius `‖x‖` when `ν ⊥ x`.
Used for `lem:23` and `lem:4U`. -/
lemma norm_greatCircle {x ν : E} (hxν : inner ℝ x ν = 0) (t : ℝ) :
    ‖greatCircle x ν t‖ = ‖x‖ := by
  rcases eq_or_ne ν 0 with rfl | hν
  · simp [greatCircle, gcRate]
  have hν' : ‖ν‖ ≠ 0 := norm_ne_zero_iff.2 hν
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), greatCircle, norm_add_sq_real,
    inner_smul_left, inner_smul_right, hxν, norm_smul, norm_smul, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  simp only [mul_zero, add_zero]
  rw [mul_pow, div_pow]
  field_simp
  have := Real.cos_sq_add_sin_sq (t * gcRate x ν)
  rw [this, mul_one]

/-- Auxiliary lemma for `lem:23` (Second variation of `F_C`) and `lem:4U` (Compact Morse–Bott). -/
lemma greatCircle_mem_sphere {x ν : E} (hxν : inner ℝ x ν = 0) (t : ℝ) :
    greatCircle x ν t ∈ sphere (0 : E) ‖x‖ := by
  rw [mem_sphere_zero_iff_norm]; exact norm_greatCircle hxν t

/-! ## The second derivative along a great circle of a `C²` function -/

section C2

variable {U : Set E} {F : E → ℝ}

/-- Auxiliary lemma for `lem:23` (Second variation of `F_C`) and `lem:4U` (Compact Morse–Bott). -/
lemma hasFDerivAt_of_contDiffOn (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) {y : E} (hy : y ∈ U) :
    HasFDerivAt F (fderiv ℝ F y) y :=
  ((hF.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hy)).hasFDerivAt

/-- Auxiliary lemma for `lem:23` (Second variation of `F_C`) and `lem:4U` (Compact Morse–Bott). -/
lemma hasFDerivAt_fderiv_of_contDiffOn (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) {y : E}
    (hy : y ∈ U) : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) y) y := by
  have h1 : ContDiffOn ℝ 1 (fun y ↦ fderiv ℝ F y) U := hF.fderiv_of_isOpen hU (by norm_num)
  exact ((h1.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hy)).hasFDerivAt

/-- Auxiliary lemma for `lem:23` (Second variation of `F_C`) and `lem:4U` (Compact Morse–Bott). -/
lemma continuousOn_fderiv_fderiv_of_contDiffOn (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) :
    ContinuousOn (fderiv ℝ (fderiv ℝ F)) U := by
  have h1 : ContDiffOn ℝ 1 (fun y ↦ fderiv ℝ F y) U := hF.fderiv_of_isOpen hU (by norm_num)
  exact (h1.fderiv_of_isOpen hU (by norm_num) : ContDiffOn ℝ 0 _ U).continuousOn

/-- Auxiliary lemma for `lem:23` (Second variation of `F_C`) and `lem:4U` (Compact Morse–Bott). -/
lemma continuousOn_fderiv_of_contDiffOn (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) :
    ContinuousOn (fderiv ℝ F) U :=
  (hF.fderiv_of_isOpen hU (by norm_num) : ContDiffOn ℝ 1 _ U).continuousOn

/-- First derivative of `F` along a great circle on the sphere. Used for `lem:23` and `lem:4U`. -/
lemma hasDerivAt_comp_greatCircle (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) {x ν : E}
    (hxν : inner ℝ x ν = 0) (hSU : sphere (0 : E) ‖x‖ ⊆ U) (t : ℝ) :
    HasDerivAt (fun t ↦ F (greatCircle x ν t))
      (fderiv ℝ F (greatCircle x ν t) (greatCircleVel x ν t)) t :=
  (hasFDerivAt_of_contDiffOn hU hF (hSU (greatCircle_mem_sphere hxν t))).comp_hasDerivAt t
    (hasDerivAt_greatCircle x ν t)

/-- The second derivative of `F` along a great circle on the sphere:
`(F ∘ γ)''(t) = D²F(γ t)[γ' t, γ' t] + DF(γ t)(γ'' t)` with `γ'' = −ω² γ`.
Used for `lem:23` and `lem:4U`. -/
lemma hasDerivAt_deriv_comp_greatCircle (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) {x ν : E}
    (hxν : inner ℝ x ν = 0) (hSU : sphere (0 : E) ‖x‖ ⊆ U) (t : ℝ) :
    HasDerivAt (deriv fun t ↦ F (greatCircle x ν t))
      (fderiv ℝ (fderiv ℝ F) (greatCircle x ν t) (greatCircleVel x ν t) (greatCircleVel x ν t)
        + fderiv ℝ F (greatCircle x ν t) ((-gcRate x ν ^ 2) • greatCircle x ν t)) t := by
  have e : (deriv fun t ↦ F (greatCircle x ν t))
      = fun t ↦ fderiv ℝ F (greatCircle x ν t) (greatCircleVel x ν t) :=
    funext fun t ↦ (hasDerivAt_comp_greatCircle hU hF hxν hSU t).deriv
  rw [e]
  have h1 : HasDerivAt (fun t ↦ fderiv ℝ F (greatCircle x ν t))
      (fderiv ℝ (fderiv ℝ F) (greatCircle x ν t) (greatCircleVel x ν t)) t :=
    (hasFDerivAt_fderiv_of_contDiffOn hU hF (hSU (greatCircle_mem_sphere hxν t))).comp_hasDerivAt
      t (hasDerivAt_greatCircle x ν t)
  exact h1.clm_apply (hasDerivAt_greatCircleVel x ν t)

/-- **The extrinsic formula for the Hessian on the sphere.** For `F` of class `C²` near the
sphere, `x ≠ 0` and `ν ⊥ x`:
`Hess_S F(x)[ν,ν] = D²F(x)[ν,ν] − (‖ν‖²/‖x‖²) DF(x) x`. Used for `lem:23` and `lem:4U`. -/
theorem sphereHess_eq (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) {x ν : E} (hx : x ≠ 0)
    (hxν : inner ℝ x ν = 0) (hSU : sphere (0 : E) ‖x‖ ⊆ U) :
    sphereHess F x ν = fderiv ℝ (fderiv ℝ F) x ν ν - (‖ν‖ / ‖x‖) ^ 2 * fderiv ℝ F x x := by
  rw [sphereHess, (hasDerivAt_deriv_comp_greatCircle hU hF hxν hSU 0).deriv, greatCircle_zero,
    greatCircleVel_zero hx, map_smul, smul_eq_mul, gcRate]
  ring

end C2

end O56

end MAIS05
