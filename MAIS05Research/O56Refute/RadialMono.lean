module

public import MAIS05Research.O56Refute.SmoothedMargin

/-!
# O56 refutation, part 2: radial monotonicity of the smoothed margin (Lemma L2)

`paper/o56.tex` §5.2, Lemma 5.3 (Radial monotonicity; called Lemma L2 in the Lean docstrings). The main
result is `O56.radial_mono`:
`e^{ℒ(θ)} · (−Dℒ(θ)θ) ≥ −3 Z log Z` with `Z = e^ℒ − 1`, i.e. `r ∂_r S ≥ 0`.

Instead of expanding `Z = ∑_J x_J` over partial choice functions, we use the equivalent closure
property: the pairs `(v, d)` with `v ≥ 0` and `d ≤ v log v` (`O56.Good`; think of `d` as the
logarithmic radial derivative `t ∂_t v` in `t = r³`) contain `(e^{−q}, −q e^{−q})` and are closed
under sums and under products with the Leibniz rule. `Z = ∏_p (1 + E_p) − 1` is built from these
operations (`good_prod_sub_one`).

`O56.phase1_inner_nonneg` is the algebraic heart of Phase 1 of Theorem T (the capture theorem, Theorem 5.6
of the paper; the phases are in its proof, Appendix A.1): along
`θ' = −g − 2λθ`, if `r' ≥ 0` and L2 holds, then `dS/dt ≥ 0` (Cauchy–Schwarz).
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped Classical

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

/-! ## The closure argument -/

/-- `Good v d`: `v ≥ 0` and `d ≤ v log v`. -/
def Good (v d : ℝ) : Prop := 0 ≤ v ∧ d ≤ v * Real.log v

lemma good_zero : Good 0 0 := by simp [Good]

lemma good_exp (q : ℝ) : Good (Real.exp (-q)) (-q * Real.exp (-q)) :=
  ⟨(Real.exp_pos _).le, by rw [Real.log_exp]; linarith [mul_comm (-q) (Real.exp (-q))]⟩

lemma mul_log_le_mul_log_add {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) :
    v * Real.log v ≤ v * Real.log (v + w) := by
  rcases hv.eq_or_lt with rfl | hv
  · simp
  · exact mul_le_mul_of_nonneg_left (Real.log_le_log hv (by linarith)) hv.le

lemma Good.add {v₁ d₁ v₂ d₂ : ℝ} (h₁ : Good v₁ d₁) (h₂ : Good v₂ d₂) :
    Good (v₁ + v₂) (d₁ + d₂) := by
  refine ⟨add_nonneg h₁.1 h₂.1, ?_⟩
  have a := mul_log_le_mul_log_add h₁.1 h₂.1
  have b := mul_log_le_mul_log_add h₂.1 h₁.1
  rw [add_comm v₂] at b
  linarith [h₁.2, h₂.2]

lemma Good.mul {v₁ d₁ v₂ d₂ : ℝ} (h₁ : Good v₁ d₁) (h₂ : Good v₂ d₂) :
    Good (v₁ * v₂) (v₁ * d₂ + d₁ * v₂) := by
  refine ⟨mul_nonneg h₁.1 h₂.1, ?_⟩
  rcases h₁.1.eq_or_lt with h | hv₁
  · subst h
    have : d₁ ≤ 0 := by simpa using h₁.2
    simp only [zero_mul, zero_add, Real.log_zero, mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg this h₂.1
  rcases h₂.1.eq_or_lt with h | hv₂
  · subst h
    have : d₂ ≤ 0 := by simpa using h₂.2
    simp only [mul_zero, add_zero, Real.log_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hv₁.le this
  rw [Real.log_mul hv₁.ne' hv₂.ne']
  have a := mul_le_mul_of_nonneg_left h₂.2 hv₁.le
  have b := mul_le_mul_of_nonneg_right h₁.2 hv₂.le
  nlinarith

lemma good_sum {ι : Type*} (s : Finset ι) {v d : ι → ℝ} (h : ∀ i ∈ s, Good (v i) (d i)) :
    Good (∑ i ∈ s, v i) (∑ i ∈ s, d i) := by
  induction s using Finset.induction_on with
  | empty => simpa using good_zero
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- `Z_s = ∏_{i ∈ s}(1 + E_i) − 1` with "derivative" `−∏(1 + E) ∑ D/(1 + E)` is good. -/
lemma good_prod_sub_one {ι : Type*} (s : Finset ι) {E D : ι → ℝ}
    (h : ∀ i ∈ s, Good (E i) (-D i)) :
    Good (∏ i ∈ s, (1 + E i) - 1) (-((∏ i ∈ s, (1 + E i)) * ∑ i ∈ s, D i / (1 + E i))) := by
  induction s using Finset.induction_on with
  | empty => simpa using good_zero
  | insert j s hj ih =>
    have hE := h j (Finset.mem_insert_self _ _)
    have ih := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    have hpos : 1 + E j ≠ 0 := by linarith [hE.1]
    set P := ∏ i ∈ s, (1 + E i)
    set W := P * ∑ i ∈ s, D i / (1 + E i)
    have key := (hE.add ih).add (hE.mul ih)
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    convert key using 1
    · ring
    · field_simp
      ring

/-- **Lemma L2 (algebraic form).** -/
lemma radial_mono_alg {ι : Type*} (s : Finset ι) {E D : ι → ℝ}
    (h : ∀ i ∈ s, Good (E i) (-D i)) :
    -((∏ i ∈ s, (1 + E i)) - 1) * Real.log ((∏ i ∈ s, (1 + E i)) - 1) ≤
      (∏ i ∈ s, (1 + E i)) * ∑ i ∈ s, D i / (1 + E i) := by
  have := (good_prod_sub_one s h).2
  linarith

/-! ## Lemma L2 for `ℒ` -/

variable {G : Type} [Group G] [Fintype G] {m : ℕ}

lemma good_expSum (θ : Param G m) (p : G × G) : Good (expSum θ p) (-qexpSum θ p) := by
  have := good_sum (rivals p) fun c _ ↦ good_exp (margin θ p c)
  simp only [expSum, qexpSum, ← Finset.sum_neg_distrib]
  convert this using 2 with c
  ring

lemma exp_smoothedLoss (θ : Param G m) :
    Real.exp (smoothedLoss θ) = ∏ p : G × G, (1 + expSum θ p) := by
  rw [smoothedLoss, Real.exp_sum]
  exact Finset.prod_congr rfl fun p _ ↦ Real.exp_log (by linarith [expSum_nonneg θ p])

variable [Nontrivial G]

/-- **Lemma L2 (radial monotonicity).** `e^ℒ · (−Dℒ(θ)θ) ≥ −3 Z log Z = 3 Z log(1/Z)`;
equivalently `r ∂_r S(θ) ≥ 0`. No sign condition on the margins is needed. -/
theorem radial_mono (θ : Param G m) :
    -3 * zeta θ * Real.log (zeta θ) ≤
      Real.exp (smoothedLoss θ) * -(fderiv ℝ smoothedLoss θ θ) := by
  have h := radial_mono_alg (Finset.univ : Finset (G × G)) fun p _ ↦ good_expSum θ p
  rw [fderiv_smoothedLoss_self, zeta, exp_smoothedLoss]
  nlinarith

/-! ## The Phase 1 inequality -/

/-- If `B ≤ A (−⟨g, θ⟩)` (L2) and `⟨θ, θ'⟩ ≥ 0` (`r' ≥ 0`) for `θ' = −g − 2λθ`, then
`−A ⟨g, θ'⟩ ‖θ‖² − B ⟨θ, θ'⟩ ≥ 0`. This is `dS/dt ≥ 0` up to a positive factor. -/
lemma phase1_inner_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g θ : E) {A B lam : ℝ} (hA : 0 ≤ A) (hL2 : B ≤ A * -inner ℝ g θ)
    (hr : 0 ≤ inner ℝ θ (-g - (2 * lam) • θ)) :
    0 ≤ -A * inner ℝ g (-g - (2 * lam) • θ) * ‖θ‖ ^ 2 - B * inner ℝ θ (-g - (2 * lam) • θ) := by
  have hcs : inner ℝ g θ ^ 2 ≤ ‖g‖ ^ 2 * ‖θ‖ ^ 2 := by
    have := abs_real_inner_le_norm g θ
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  simp only [inner_sub_right, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm g θ] at hr ⊢
  set p := inner ℝ g θ
  have h1 : 0 ≤ A * (‖g‖ ^ 2 * ‖θ‖ ^ 2 - p ^ 2) := mul_nonneg hA (by linarith)
  have h2 : 0 ≤ (A * -p - B) * (-p - 2 * lam * ‖θ‖ ^ 2) := mul_nonneg (by linarith) hr
  nlinarith

end O56

end MAIS05
