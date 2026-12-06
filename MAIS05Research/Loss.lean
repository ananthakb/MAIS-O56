module

public import MAIS05Research.GradFlow

/-!
# Milestones 2–3: facts about the `x²` loss

* `contDiff_loss`: `L_λ` is `C^∞` (`ceOf ∘ logitVec + λ‖·‖²`, with `ceOf` the log-sum-exp
  cross-entropy of a logit vector and `logitVec` the cubic logit map);
* `gradient_loss`: `∇L_λ(θ) = ∇CE(θ) + 2λθ`;
* `logitVec_smul`, `centeredLogit_smul`: the logits are homogeneous cubic;
* `fderiv_logitVec_self`: Euler's identity `Dℓ(θ)θ = 3ℓ(θ)`;
* `sinkHyp_loss`: the origin is a nondegenerate sink, `∇L_λ(θ) = 2λθ + h(θ)` with
  `‖h x - h y‖ ≤ K₀ ρ ‖x - y‖` on balls of radius `ρ ≤ r₁` (`MAIS05.SinkHyp`);
* `eq_zero_of_isCritical_of_centeredLogit_eq_zero` (milestone 3): a critical point with zero
  centred logits is the origin (Euler identity + uniform softmax).
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics

namespace MAIS05

/-! ## Homogeneous maps -/

section Homog

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The derivative of a `(k+1)`-homogeneous map is `k`-homogeneous. -/
lemma fderiv_smul_of_homog {g : E → F} (hg : Differentiable ℝ g) {k : ℕ}
    (hk : ∀ (s : ℝ) x, g (s • x) = s ^ (k + 1) • g x) {s : ℝ} (hs : s ≠ 0) (x : E) :
    fderiv ℝ g (s • x) = s ^ k • fderiv ℝ g x := by
  have h1 : HasFDerivAt (fun y ↦ g (s • y))
      ((fderiv ℝ g (s • x)).comp (s • ContinuousLinearMap.id ℝ E)) x :=
    (hg (s • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul s)
  have h2 : HasFDerivAt (fun y ↦ g (s • y)) (s ^ (k + 1) • fderiv ℝ g x) x := by
    simp_rw [hk]; exact (hg x).hasFDerivAt.const_smul _
  have h := h1.unique h2
  ext v
  have hv := congrArg (fun L : E →L[ℝ] F ↦ L v) h
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul] at hv
  refine smul_right_injective F hs ?_
  simp only [smul_apply]
  rw [hv, smul_smul, pow_succ']

/-- A `(k+1)`-homogeneous `C¹` map (`k ≥ 1`) has `‖Dg(x)‖ ≤ C ‖x‖^k`. -/
lemma norm_fderiv_le_of_homog [FiniteDimensional ℝ E] {g : E → F} (hg : ContDiff ℝ 1 g) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : ∀ (s : ℝ) x, g (s • x) = s ^ (k + 1) • g x) :
    ∃ C, 0 ≤ C ∧ ∀ x, ‖fderiv ℝ g x‖ ≤ C * ‖x‖ ^ k := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn
    (hg.continuous_fderiv one_ne_zero).continuousOn
  have hd := hg.differentiable one_ne_zero
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx
    have h2 := fderiv_smul_of_homog hd hk (two_ne_zero) (0 : E)
    rw [smul_zero] at h2
    have h3 : (1 - (2 : ℝ) ^ k) • fderiv ℝ g 0 = 0 := by
      rw [sub_smul, one_smul, ← h2, sub_self]
    have h4 : (1 - (2 : ℝ) ^ k) ≠ 0 := by
      have : (2 : ℝ) ≤ 2 ^ k := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk1
      linarith
    rw [smul_eq_zero] at h3
    rw [h3.resolve_left h4, norm_zero]
    positivity
  · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
      simp [norm_smul, hn]
    have e : x = ‖x‖ • (‖x‖⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
    rw [e, fderiv_smul_of_homog hd hk hn, norm_smul, ← e, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (norm_nonneg _) _), mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC _ hu).trans (le_max_left _ _)) (by positivity)

/-- Euler's identity for a `(k+1)`-homogeneous map: `Dg(x) x = (k+1) g(x)`. -/
lemma fderiv_self_of_homog {g : E → F} (hg : Differentiable ℝ g) {k : ℕ}
    (hk : ∀ (s : ℝ) x, g (s • x) = s ^ (k + 1) • g x) (x : E) :
    fderiv ℝ g x x = ((k : ℝ) + 1) • g x := by
  have h1 : HasDerivAt (fun s : ℝ ↦ g (s • x)) (fderiv ℝ g ((1 : ℝ) • x) ((1 : ℝ) • x)) 1 := by
    have := (hg ((1 : ℝ) • x)).hasFDerivAt.comp_hasDerivAt (1 : ℝ)
      ((hasDerivAt_id (1 : ℝ)).smul_const x)
    simpa [Function.comp_def] using this
  have h2 : HasDerivAt (fun s : ℝ ↦ g (s • x)) ((((k + 1 : ℕ) : ℝ) * 1 ^ k) • g x) 1 := by
    simp_rw [hk]; exact (hasDerivAt_pow (k + 1) 1).smul_const (g x)
  have := h1.unique h2
  simpa using this

end Homog

/-! ## The `x²` logits and the cross-entropy -/

variable {G : Type} [Group G] [Fintype G] {m : ℕ}

/-- The logits as a vector in `ℝ^{G³}`. -/
def logitVec (θ : Param G m) : G × G × G → ℝ := fun x ↦ logit .quad θ x.1 x.2.1 x.2.2

variable (G) in
/-- The cross-entropy of a logit vector `z ∈ ℝ^{G³}`. -/
def ceOf (z : G × G × G → ℝ) : ℝ := (1 / (Fintype.card G : ℝ) ^ 2) *
    ∑ a, ∑ b, (Real.log (∑ c, Real.exp (z (a, b, c))) - z (a, b, a * b))

omit [Group G] in
lemma contDiff_logitVec {n : ℕ∞} : ContDiff ℝ n (logitVec (G := G) (m := m)) := by
  refine contDiff_pi.2 fun x ↦ ?_
  unfold logitVec logit u v w
  simp only [Activation.fn_quad]
  fun_prop

lemma contDiff_ceOf {n : ℕ∞} : ContDiff ℝ n (ceOf G) := by
  unfold ceOf
  refine contDiff_const.mul (ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦ ?_)
  refine ContDiff.sub (ContDiff.log ?_ fun z ↦ ?_) ?_
  · exact ContDiff.sum fun c _ ↦ ContDiff.exp (by fun_prop)
  · exact (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  · fun_prop

omit [Group G] [Fintype G] in
lemma logitVec_smul (s : ℝ) (θ : Param G m) : logitVec (s • θ) = s ^ (2 + 1) • logitVec θ := by
  funext x
  simp only [logitVec, logit, u, v, w, Activation.fn_quad, PiLp.smul_apply, smul_eq_mul,
    Pi.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

omit [Group G] in
lemma centeredLogit_eq (θ : Param G m) (x : G × G × G) :
    centeredLogit .quad θ x =
      logitVec θ x - (1 / (Fintype.card G : ℝ)) * ∑ c', logitVec θ (x.1, x.2.1, c') := rfl

omit [Group G] in
lemma centeredLogit_smul (s : ℝ) (θ : Param G m) :
    centeredLogit .quad (s • θ) = s ^ 3 • centeredLogit .quad θ := by
  funext x
  simp only [centeredLogit_eq, logitVec_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

omit [Group G] in
/-- Euler's identity for the cubic logits. -/
lemma fderiv_logitVec_self (θ : Param G m) :
    fderiv ℝ logitVec θ θ = (3 : ℝ) • logitVec θ := by
  have := fderiv_self_of_homog (contDiff_logitVec (n := 1)).differentiable_one
    (logitVec_smul (G := G) (m := m)) θ
  rw [this]; norm_num

lemma crossEntropy_quad_eq : (crossEntropy .quad : Param G m → ℝ) = ceOf G ∘ logitVec := rfl

lemma contDiff_crossEntropy {n : ℕ∞} : ContDiff ℝ n (crossEntropy .quad : Param G m → ℝ) := by
  rw [crossEntropy_quad_eq]; exact contDiff_ceOf.comp contDiff_logitVec

lemma contDiff_loss {n : ℕ∞} (lam : ℝ) : ContDiff ℝ n (loss G .quad m lam) := by
  have : loss G .quad m lam = fun θ ↦ crossEntropy .quad θ + lam * ‖θ‖ ^ 2 := rfl
  rw [this]
  exact contDiff_crossEntropy.add (contDiff_const.mul (contDiff_norm_sq ℝ))

/-! ## Gradients -/

section Grad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma gradient_eq_of_hasFDerivAt {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x ξ : E} (h : HasFDerivAt f f' x)
    (hξ : ∀ v, inner ℝ ξ v = f' v) : gradient f x = ξ := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [← fderiv_apply_eq_inner_gradient, h.fderiv, hξ]

lemma norm_gradient (f : E → ℝ) (x : E) : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  simp [gradient]

end Grad

/-- `∇L_λ(θ) = ∇CE(θ) + 2λθ`. -/
lemma gradient_loss (lam : ℝ) (θ : Param G m) :
    gradient (loss G .quad m lam) θ =
      gradient (crossEntropy .quad : Param G m → ℝ) θ + (2 * lam) • θ := by
  have hCE : HasFDerivAt (crossEntropy .quad : Param G m → ℝ)
      (fderiv ℝ (crossEntropy .quad : Param G m → ℝ) θ) θ :=
    ((contDiff_crossEntropy (n := 1)).differentiable_one θ).hasFDerivAt
  have hN := (hasStrictFDerivAt_norm_sq θ).hasFDerivAt.const_mul lam
  have h := hCE.add hN
  refine gradient_eq_of_hasFDerivAt (f := loss G .quad m lam) h fun v ↦ ?_
  simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
    inner_add_left, inner_smul_left, fderiv_apply_eq_inner_gradient, RCLike.conj_to_real]
  push_cast
  ring

lemma continuous_gradient_loss (lam : ℝ) : Continuous (gradient (loss G .quad m lam)) :=
  continuous_gradient_of_contDiff (contDiff_loss (n := 1) lam)

/-! ## The sink at the origin -/

/-- `‖DCE(θ)‖ ≤ C ‖θ‖²` near the origin. -/
lemma norm_fderiv_crossEntropy_le :
    ∃ C, 0 ≤ C ∧ ∀ θ : Param G m, ‖θ‖ ≤ 1 →
      ‖fderiv ℝ (crossEntropy .quad : Param G m → ℝ) θ‖ ≤ C * ‖θ‖ ^ 2 := by
  obtain ⟨C₁, hC₁, h₁⟩ := norm_fderiv_le_of_homog (contDiff_logitVec (G := G) (m := m) (n := 1))
    (by norm_num : 1 ≤ 2) (logitVec_smul (G := G) (m := m))
  have hc : ContinuousOn (fun θ : Param G m ↦ fderiv ℝ (ceOf G) (logitVec θ))
      (Metric.closedBall 0 1) :=
    ((contDiff_ceOf (n := 1)).continuous_fderiv one_ne_zero).comp_continuousOn
      (contDiff_logitVec (n := 0)).continuous.continuousOn
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Param G m) 1).exists_bound_of_continuousOn hc
  refine ⟨max M 0 * C₁, mul_nonneg (le_max_right _ _) hC₁, fun θ hθ ↦ ?_⟩
  have hθ' : θ ∈ Metric.closedBall (0 : Param G m) 1 := by simpa using hθ
  rw [crossEntropy_quad_eq, fderiv_comp θ ((contDiff_ceOf (n := 1)).differentiable_one _)
    ((contDiff_logitVec (n := 1)).differentiable_one _)]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul ((hM θ hθ').trans (le_max_left _ _)) (h₁ θ) (norm_nonneg _)
    (le_max_right _ _)

/-- The quantitative second-order vanishing of `∇CE` at the origin. -/
lemma exists_lip_gradient_crossEntropy :
    ∃ r₀ K, 0 < r₀ ∧ 0 ≤ K ∧ gradient (crossEntropy .quad : Param G m → ℝ) 0 = 0 ∧
      ∀ ρ, 0 ≤ ρ → ρ ≤ r₀ → ∀ x ∈ Metric.closedBall (0 : Param G m) ρ,
        ∀ y ∈ Metric.closedBall (0 : Param G m) ρ,
          ‖gradient (crossEntropy .quad : Param G m → ℝ) x -
            gradient (crossEntropy .quad : Param G m → ℝ) y‖ ≤ K * ρ * ‖x - y‖ := by
  set CE := (crossEntropy .quad : Param G m → ℝ)
  obtain ⟨C, hC0, hC⟩ := norm_fderiv_crossEntropy_le (G := G) (m := m)
  have hg0 : gradient CE 0 = 0 := by
    rw [← norm_eq_zero, norm_gradient]
    have := hC 0 (by simp)
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero] at this
    exact le_antisymm this (norm_nonneg _)
  -- `∇CE` is `C²`
  have hgrad : ContDiff ℝ 2 (gradient CE) := by
    have : gradient CE = fun x ↦ (InnerProductSpace.toDual ℝ (Param G m)).symm (fderiv ℝ CE x) :=
      rfl
    rw [this]
    exact (InnerProductSpace.toDual ℝ (Param G m)).symm.toContinuousLinearEquiv.contDiff.comp
      ((contDiff_crossEntropy (n := 3)).fderiv_right (by norm_num))
  -- its derivative vanishes at `0`
  have hH0 : HasFDerivAt (gradient CE) (0 : Param G m →L[ℝ] Param G m) 0 := by
    refine HasFDerivAt.of_isLittleO ?_
    simp only [hg0, sub_zero, zero_apply]
    have h1 : (fun x : Param G m ↦ gradient CE x) =O[𝓝 0] fun x ↦ ‖x‖ ^ 2 := by
      refine IsBigO.of_bound C ?_
      filter_upwards [Metric.closedBall_mem_nhds (0 : Param G m) one_pos] with x hx
      rw [norm_gradient, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hC x (by simpa using hx)
    exact h1.trans_isLittleO (isLittleO_norm_pow_id one_lt_two)
  obtain ⟨K, t, ht, hK⟩ := ((hgrad.fderiv_right (m := 1) (by norm_num)).contDiffAt
    (x := (0 : Param G m))).exists_lipschitzOnWith
  obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.1 ht
  refine ⟨ε / 2, K, half_pos hε, K.2, hg0, fun ρ hρ0 hρ x hx y hy ↦ ?_⟩
  have hball : Metric.closedBall (0 : Param G m) ρ ⊆ t :=
    (Metric.closedBall_subset_ball (by linarith)).trans hεt
  have hd : ∀ z ∈ Metric.closedBall (0 : Param G m) ρ, DifferentiableAt ℝ (gradient CE) z :=
    fun z _ ↦ (hgrad.differentiable (by norm_num)) z
  have hbound : ∀ z ∈ Metric.closedBall (0 : Param G m) ρ, ‖fderiv ℝ (gradient CE) z‖ ≤ K * ρ := by
    intro z hz
    have := hK.norm_sub_le (hball hz) (hball (Metric.mem_closedBall_self hρ0))
    rw [hH0.fderiv, sub_zero, sub_zero] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ K.2)
    simpa using hz
  have := (convex_closedBall (0 : Param G m) ρ).norm_image_sub_le_of_norm_fderiv_le hd hbound hy hx
  simpa using this

/-- **The origin is a nondegenerate sink of `L_λ` (`λ > 0`).** -/
theorem sinkHyp_loss {lam : ℝ} (hlam : 0 < lam) :
    ∃ r₁ K₀, SinkHyp (loss G .quad m lam) (2 * lam) r₁ K₀ := by
  obtain ⟨r₀, K, hr₀, hK, hg0, hlip⟩ := exists_lip_gradient_crossEntropy (G := G) (m := m)
  refine ⟨min r₀ (2 * lam / (8 * K + 1)), K, ⟨by linarith, lt_min hr₀ (by positivity), hK, ?_,
    ?_, fun ρ hρ0 hρ x hx y hy ↦ ?_⟩⟩
  · have h1 : min r₀ (2 * lam / (8 * K + 1)) ≤ 2 * lam / (8 * K + 1) := min_le_right _ _
    have h2 : 8 * K * (2 * lam / (8 * K + 1)) ≤ 2 * lam := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    calc 8 * K * min r₀ (2 * lam / (8 * K + 1)) ≤ 8 * K * (2 * lam / (8 * K + 1)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ _ := h2
  · rw [gradient_loss, hg0, smul_zero, add_zero]
  · simp only [gradient_loss, add_sub_cancel_right]
    exact hlip ρ hρ0 (hρ.trans (min_le_left _ _)) x hx y hy

/-! ## Milestone 3: zero-logit critical points -/

/-- If the logits are constant in the answer `c`, the cross-entropy is constant along the ray
through `z`, so its derivative in the direction `z` vanishes (uniform softmax). -/
lemma fderiv_ceOf_self_of_const {z : G × G × G → ℝ}
    (hz : ∀ a b c, z (a, b, c) = z (a, b, a * b)) : fderiv ℝ (ceOf G) z z = 0 := by
  have hconst : ∀ s : ℝ, ceOf G (s • z) = ceOf G 0 := by
    intro s
    simp only [ceOf, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Real.exp_zero, hz]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, sub_zero]
    rw [Real.log_mul (by exact_mod_cast Fintype.card_ne_zero) (Real.exp_pos _).ne',
      Real.log_exp]
    ring
  have h1 : HasDerivAt (fun s : ℝ ↦ ceOf G (s • z)) (fderiv ℝ (ceOf G) ((1 : ℝ) • z)
      ((1 : ℝ) • z)) 1 := by
    have := ((contDiff_ceOf (n := 1)).differentiable_one ((1 : ℝ) • z)).hasFDerivAt.comp_hasDerivAt
      (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).smul_const z)
    simpa [Function.comp_def] using this
  have h2 : HasDerivAt (fun s : ℝ ↦ ceOf G (s • z)) 0 1 := by
    simp_rw [hconst]; exact hasDerivAt_const _ _
  have := h1.unique h2
  simpa using this

/-- **Milestone 3.** A critical point of `L_λ` (`λ > 0`, `σ = x²`) with zero centred logits is the
origin. -/
theorem eq_zero_of_isCritical_of_centeredLogit_eq_zero {lam : ℝ} (hlam : 0 < lam)
    {θ : Param G m} (hcrit : gradient (loss G .quad m lam) θ = 0)
    (hℓ : centeredLogit .quad θ = 0) : θ = 0 := by
  have hz : ∀ a b c, logitVec θ (a, b, c) = logitVec θ (a, b, a * b) := by
    have h : ∀ a b c, logitVec θ (a, b, c) =
        (1 / (Fintype.card G : ℝ)) * ∑ c', logitVec θ (a, b, c') := by
      intro a b c
      have := congrFun hℓ (a, b, c)
      rw [centeredLogit_eq] at this
      simp only [Pi.zero_apply] at this
      linarith
    intro a b c
    rw [h a b c, h a b (a * b)]
  -- `DCE(θ) θ = 0`
  have hCE : fderiv ℝ (crossEntropy .quad : Param G m → ℝ) θ θ = 0 := by
    rw [crossEntropy_quad_eq, fderiv_comp θ ((contDiff_ceOf (n := 1)).differentiable_one _)
      ((contDiff_logitVec (n := 1)).differentiable_one _), ContinuousLinearMap.comp_apply,
      fderiv_logitVec_self, map_smul, fderiv_ceOf_self_of_const hz, smul_zero]
  have h0 : inner ℝ (gradient (loss G .quad m lam) θ) θ = 0 := by rw [hcrit, inner_zero_left]
  rw [gradient_loss, inner_add_left, ← fderiv_apply_eq_inner_gradient, hCE, inner_smul_left,
    real_inner_self_eq_norm_sq] at h0
  simp only [RCLike.conj_to_real, zero_add] at h0
  have : ‖θ‖ ^ 2 = 0 := by
    rcases mul_eq_zero.1 h0 with h | h
    · linarith
    · exact h
  simpa using this

end MAIS05
