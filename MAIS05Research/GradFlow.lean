module

public import MAIS05Research.Gronwall

/-!
# Generic facts about gradient-flow trajectories

For `f : E → ℝ` of class `C¹` and a trajectory `γ` with `γ' = -∇f(γ)` on `[0, ∞)`
(`MAIS05.IsGradTraj`):

* `IsGradTraj.antitoneOn`: `f ∘ γ` is nonincreasing;
* `IsGradTraj.dist_le`: two trajectories staying in a set where `∇f` is `K`-Lipschitz satisfy
  `e^{-KT} ‖γ₁ 0 - γ₂ 0‖ ≤ ‖γ₁ T - γ₂ T‖ ≤ e^{KT} ‖γ₁ 0 - γ₂ 0‖`;
* `IsGradTraj.gradient_eq_zero_of_tendsto`: a limit point of a convergent trajectory is critical.

## Sinks (milestone 5, first half)

Assume `∇f(x) = c x + h(x)` with `c > 0` and `‖h x - h y‖ ≤ K₀ ρ ‖x - y‖` on balls of radius
`ρ ≤ r₁`, where `8 K₀ r₁ ≤ c` (`SinkHyp`). Then:

* `SinkHyp.trap`: once `‖γ(T)‖ < r₁`, `‖γ(t)‖² ≤ r₁² e^{-(3c/2)(t-T)}` for `t ≥ T`;
* `SinkHyp.tendsto_lim`: `y(t) = e^{ct} γ(t)` converges (the limit direction `v`);
* `SinkHyp.lim_antilipschitz`: for two trajectories trapped at the same time `T`,
  `‖v₁ - v₂‖ ≥ e^{-4K₀r₁/(3c)} e^{cT} ‖γ₁(T) - γ₂(T)‖` (integrable-rate Grönwall).
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set

namespace MAIS05

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma fderiv_apply_eq_inner_gradient (f : E → ℝ) (x v : E) :
    fderiv ℝ f x v = inner ℝ (gradient f x) v := by
  simp [gradient, InnerProductSpace.toDual_symm_apply]

/-- The objective is nonincreasing along a gradient-flow trajectory. -/
lemma IsGradTraj.antitoneOn {f : E → ℝ} (hf : ContDiff ℝ 1 f) {γ : ℝ → E}
    (h : IsGradTraj f γ) : AntitoneOn (fun t ↦ f (γ t)) (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (f' := fun t ↦ fderiv ℝ f (γ t) (-gradient f (γ t))) ?_ ?_ ?_
  · exact hf.continuous.comp_continuousOn h.continuousOn
  · intro t ht
    rw [interior_Ici] at ht
    exact (((hf.differentiable one_ne_zero) (γ t)).hasFDerivAt.comp_hasDerivAt t
      (h.hasDerivAt ht)).hasDerivWithinAt
  · intro t _
    rw [fderiv_apply_eq_inner_gradient, inner_neg_right, real_inner_self_eq_norm_sq]
    exact neg_nonpos.2 (sq_nonneg _)

lemma IsGradTraj.le_initial {f : E → ℝ} (hf : ContDiff ℝ 1 f) {γ : ℝ → E}
    (h : IsGradTraj f γ) {t : ℝ} (ht : 0 ≤ t) : f (γ t) ≤ f (γ 0) :=
  h.antitoneOn hf (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht

/-- Two trajectories that stay, on `[0, T]`, in a set where `∇f` is `K`-Lipschitz. -/
theorem IsGradTraj.dist_le {f : E → ℝ} {γ₁ γ₂ : ℝ → E} (h₁ : IsGradTraj f γ₁)
    (h₂ : IsGradTraj f γ₂) {S : Set E} {K : NNReal} (hK : LipschitzOnWith K (gradient f) S)
    {T : ℝ} (hT : 0 ≤ T) (hS₁ : ∀ t ∈ Icc 0 T, γ₁ t ∈ S) (hS₂ : ∀ t ∈ Icc 0 T, γ₂ t ∈ S) :
    ‖γ₁ T - γ₂ T‖ ≤ ‖γ₁ 0 - γ₂ 0‖ * Real.exp (K * T) ∧
      ‖γ₁ 0 - γ₂ 0‖ * Real.exp (-(K * T)) ≤ ‖γ₁ T - γ₂ T‖ := by
  have := gronwall_const (z := fun t ↦ γ₁ t - γ₂ t)
    (z' := fun t ↦ -gradient f (γ₁ t) - -gradient f (γ₂ t)) (K := K) hT
    ((h₁.continuousOn.mono Icc_subset_Ici_self).sub (h₂.continuousOn.mono Icc_subset_Ici_self))
    (fun t ht ↦ (h₁.hasDerivAt ht.1).sub (h₂.hasDerivAt ht.1)) (fun t ht ↦ ?_)
  · simpa using this
  · rw [neg_sub_neg, norm_sub_rev]
    exact hK.norm_sub_le (hS₁ t (Ioo_subset_Icc_self ht)) (hS₂ t (Ioo_subset_Icc_self ht))

/-- The limit of a convergent gradient-flow trajectory is a critical point. -/
theorem IsGradTraj.gradient_eq_zero_of_tendsto {f : E → ℝ} (hf : Continuous (gradient f))
    {γ : ℝ → E} (h : IsGradTraj f γ) {x : E} (hx : Tendsto γ atTop (𝓝 x)) :
    gradient f x = 0 := by
  set d := -gradient f x with hd
  by_contra hne
  have hd0 : 0 < ‖d‖ := by rw [hd, norm_neg]; exact norm_pos_iff.2 hne
  have hvel : Tendsto (fun t ↦ -gradient f (γ t)) atTop (𝓝 d) :=
    ((hf.tendsto x).comp hx).neg
  -- eventually the velocity is within `‖d‖/2` of `d`
  have hev : ∀ᶠ t in atTop, ‖-gradient f (γ t) - d‖ ≤ ‖d‖ / 2 :=
    (hvel.sub_const d).norm.eventually (ge_mem_nhds (by simpa using half_pos hd0))
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (hev.and (eventually_gt_atTop 0))
  -- hence `‖γ(t+1) - γ(t)‖ ≥ ‖d‖/2` for `t ≥ t₀`
  have hgap : ∀ t ≥ t₀, ‖d‖ / 2 ≤ ‖γ (t + 1) - γ t‖ := by
    intro t ht
    have hpos : 0 < t := (ht₀ t ht).2
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s ↦ γ s - s • d)
      (f' := fun s ↦ -gradient f (γ s) - d) (C := ‖d‖ / 2) (a := t) (b := t + 1)
      (fun s hs ↦ by
        have := ((h.hasDerivAt (hpos.trans_le hs.1)).sub
          ((hasDerivAt_id' s).smul_const d)).hasDerivWithinAt (s := Icc t (t + 1))
        convert this using 1
        simp)
      (fun s hs ↦ (ht₀ s (ht.trans hs.1)).1) (t + 1) ⟨by linarith, le_rfl⟩
    have e : γ (t + 1) - (t + 1) • d - (γ t - t • d) = (γ (t + 1) - γ t) - d := by
      rw [add_smul, one_smul]; abel
    rw [e, show ‖d‖ / 2 * (t + 1 - t) = ‖d‖ / 2 by ring] at hmvt
    have := norm_sub_norm_le d ((γ (t + 1) - γ t))
    rw [← norm_neg (d - _), neg_sub] at this
    linarith
  have hlim : Tendsto (fun t ↦ ‖γ (t + 1) - γ t‖) atTop (𝓝 0) := by
    have := (hx.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).sub hx
    simpa using this.norm
  have := ge_of_tendsto hlim (eventually_atTop.2 ⟨t₀, hgap⟩)
  linarith

/-! ## Sinks -/

/-- Hypotheses for a nondegenerate sink at `0`: `∇f(x) = c x + h(x)` where `h` vanishes to second
order in the quantitative sense `‖h x - h y‖ ≤ K₀ ρ ‖x - y‖` on `closedBall 0 ρ`, `ρ ≤ r₁`. -/
structure SinkHyp (f : E → ℝ) (c r₁ K₀ : ℝ) : Prop where
  c_pos : 0 < c
  r₁_pos : 0 < r₁
  K₀_nonneg : 0 ≤ K₀
  small : 8 * K₀ * r₁ ≤ c
  grad_zero : gradient f 0 = 0
  lip : ∀ ρ, 0 ≤ ρ → ρ ≤ r₁ → ∀ x ∈ Metric.closedBall (0 : E) ρ, ∀ y ∈ Metric.closedBall (0 : E) ρ,
    ‖(gradient f x - c • x) - (gradient f y - c • y)‖ ≤ K₀ * ρ * ‖x - y‖

namespace SinkHyp

variable {f : E → ℝ} {c r₁ K₀ : ℝ}

lemma norm_h_le (hS : SinkHyp f c r₁ K₀) {x : E} (hx : ‖x‖ ≤ r₁) :
    ‖gradient f x - c • x‖ ≤ K₀ * ‖x‖ * ‖x‖ := by
  have := hS.lip ‖x‖ (norm_nonneg x) hx x (by simp) 0 (by simp)
  simpa [hS.grad_zero] using this

/-- **Trapping.** A trajectory that enters the ball of radius `r₁` at time `T` decays
exponentially: `‖γ t‖² ≤ r₁² e^{-(3c/2)(t-T)}`. -/
theorem trap (hS : SinkHyp f c r₁ K₀) {γ : ℝ → E} (h : IsGradTraj f γ) {T : ℝ} (hT : 0 ≤ T)
    (hγT : ‖γ T‖ < r₁) {t : ℝ} (ht : T ≤ t) :
    ‖γ t‖ ^ 2 ≤ r₁ ^ 2 * Real.exp (-(3 * c / 2) * (t - T)) := by
  have hc := hS.c_pos
  refine image_le_of_deriv_right_lt_deriv_boundary' (f := fun s ↦ ‖γ s‖ ^ 2)
    (f' := fun s ↦ 2 * inner ℝ (γ s) (-gradient f (γ s))) (a := T) (b := t)
    (B := fun s ↦ r₁ ^ 2 * Real.exp (-(3 * c / 2) * (s - T)))
    (B' := fun s ↦ r₁ ^ 2 * (Real.exp (-(3 * c / 2) * (s - T)) * (-(3 * c / 2))))
    ?_ ?_ ?_ ?_ ?_ ?_ ⟨ht, le_rfl⟩
  · exact (h.continuousOn.mono fun s (hs : s ∈ Icc T t) ↦ mem_Ici.2 (hT.trans hs.1)).norm.pow 2
  · intro s hs
    exact ((h s (hT.trans hs.1)).mono fun u hu ↦ mem_Ici.2
      ((hT.trans hs.1).trans hu)).norm_sq
  · show ‖γ T‖ ^ 2 ≤ r₁ ^ 2 * Real.exp (-(3 * c / 2) * (T - T))
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) hγT.le 2
  · fun_prop
  · intro s _
    have := ((((hasDerivAt_id s).sub_const T).const_mul (-(3 * c / 2))).exp.const_mul
      (r₁ ^ 2)).hasDerivWithinAt (s := Ici s)
    simpa using this
  · intro s hs heq
    have hB : r₁ ^ 2 * Real.exp (-(3 * c / 2) * (s - T)) ≤ r₁ ^ 2 := by
      have : Real.exp (-(3 * c / 2) * (s - T)) ≤ 1 := Real.exp_le_one_iff.2 (by
        nlinarith [hs.1])
      nlinarith [sq_nonneg r₁]
    have hBpos : 0 < r₁ ^ 2 * Real.exp (-(3 * c / 2) * (s - T)) :=
      mul_pos (pow_pos hS.r₁_pos 2) (Real.exp_pos _)
    have hnorm : ‖γ s‖ ≤ r₁ := by
      have : ‖γ s‖ ^ 2 ≤ r₁ ^ 2 := heq ▸ hB
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hS.r₁_pos.le two_ne_zero).1 this
    have hh := hS.norm_h_le hnorm
    have hin : inner ℝ (γ s) (-gradient f (γ s)) =
        -(c * ‖γ s‖ ^ 2) - inner ℝ (γ s) (gradient f (γ s) - c • γ s) := by
      rw [inner_neg_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    have hcs := neg_le_of_abs_le (abs_real_inner_le_norm (γ s) (gradient f (γ s) - c • γ s))
    have hK : K₀ * ‖γ s‖ ≤ c / 8 := by
      have := mul_le_mul_of_nonneg_left hnorm hS.K₀_nonneg
      nlinarith [hS.small]
    have hupos : 0 < ‖γ s‖ ^ 2 := heq ▸ hBpos
    have h3 : ‖γ s‖ * ‖gradient f (γ s) - c • γ s‖ ≤ c / 8 * ‖γ s‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hh (norm_nonneg (γ s))
      nlinarith [norm_nonneg (γ s)]
    rw [hin]
    have : r₁ ^ 2 * (Real.exp (-(3 * c / 2) * (s - T)) * -(3 * c / 2)) =
        -(3 * c / 2) * ‖γ s‖ ^ 2 := by rw [heq]; ring
    rw [this]
    nlinarith

/-- Norm form of trapping: `‖γ t‖ ≤ r₁ e^{-(3c/4)(t-T)}`. -/
theorem trap_norm (hS : SinkHyp f c r₁ K₀) {γ : ℝ → E} (h : IsGradTraj f γ) {T : ℝ}
    (hT : 0 ≤ T) (hγT : ‖γ T‖ < r₁) {t : ℝ} (ht : T ≤ t) :
    ‖γ t‖ ≤ r₁ * Real.exp (-(3 * c / 4) * (t - T)) := by
  have h1 := hS.trap h hT hγT ht
  have h2 : r₁ ^ 2 * Real.exp (-(3 * c / 2) * (t - T)) =
      (r₁ * Real.exp (-(3 * c / 4) * (t - T))) ^ 2 := by
    rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
  rw [h2] at h1
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg hS.r₁_pos.le (Real.exp_pos _).le) two_ne_zero).1 h1

lemma trap_le (hS : SinkHyp f c r₁ K₀) {γ : ℝ → E} (h : IsGradTraj f γ) {T : ℝ}
    (hT : 0 ≤ T) (hγT : ‖γ T‖ < r₁) {t : ℝ} (ht : T ≤ t) : ‖γ t‖ ≤ r₁ := by
  have := hS.trap_norm h hT hγT ht
  have he : Real.exp (-(3 * c / 4) * (t - T)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [hS.c_pos])
  nlinarith [hS.r₁_pos]

/-- A trapped trajectory tends to `0`. -/
theorem tendsto_zero (hS : SinkHyp f c r₁ K₀) {γ : ℝ → E} (h : IsGradTraj f γ) {T : ℝ}
    (hT : 0 ≤ T) (hγT : ‖γ T‖ < r₁) : Tendsto γ atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun t ↦ r₁ * Real.exp (-(3 * c / 4) * (t - T))) atTop (𝓝 0) := by
    have : Tendsto (fun t ↦ -(3 * c / 4) * (t - T)) atTop atBot := by
      simp_rw [sub_eq_add_neg]
      exact Tendsto.const_mul_atTop_of_neg (by linarith [hS.c_pos])
        (tendsto_atTop_add_const_right _ _ tendsto_id)
    simpa using (Real.tendsto_exp_atBot.comp this).const_mul r₁
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_atTop.2 ⟨T, fun t ht ↦ hS.trap_norm h hT hγT ht⟩) hlim

/-- The rescaled trajectory `y(t) = e^{ct} γ(t)`. -/
def resc (c : ℝ) (γ : ℝ → E) (t : ℝ) : E := Real.exp (c * t) • γ t

lemma hasDerivAt_resc {γ : ℝ → E} (h : IsGradTraj f γ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (resc c γ) (-(Real.exp (c * t) • (gradient f (γ t) - c • γ t))) t := by
  have e : resc c γ = fun x ↦ Real.exp (c * x) • γ x := rfl
  rw [e]
  have h1 : HasDerivAt (fun x ↦ Real.exp (c * x)) (Real.exp (c * t) * c) t := by
    simpa using ((hasDerivAt_id t).const_mul c).exp
  have := h1.smul (h.hasDerivAt ht)
  convert this using 1
  simp only [smul_sub, smul_neg, smul_smul]
  abel

lemma norm_deriv_resc_le (hS : SinkHyp f c r₁ K₀) {γ : ℝ → E} (h : IsGradTraj f γ) {T : ℝ}
    (hT : 0 ≤ T) (hγT : ‖γ T‖ < r₁) {t : ℝ} (ht : T ≤ t) :
    ‖Real.exp (c * t) • (gradient f (γ t) - c • γ t)‖ ≤
      K₀ * r₁ ^ 2 * Real.exp (3 * c / 2 * T) * Real.exp (-(c / 2) * t) := by
  have hn := hS.trap_norm h hT hγT ht
  have hle := hS.trap_le h hT hγT ht
  have hh := hS.norm_h_le hle
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hsq : ‖γ t‖ * ‖γ t‖ ≤ (r₁ * Real.exp (-(3 * c / 4) * (t - T))) ^ 2 := by
    rw [sq]; exact mul_le_mul hn hn (norm_nonneg _) (mul_nonneg hS.r₁_pos.le (Real.exp_pos _).le)
  calc Real.exp (c * t) * ‖gradient f (γ t) - c • γ t‖
      ≤ Real.exp (c * t) * (K₀ * (r₁ * Real.exp (-(3 * c / 4) * (t - T))) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        rw [mul_assoc] at hh
        exact hh.trans (mul_le_mul_of_nonneg_left hsq hS.K₀_nonneg)
    _ = K₀ * r₁ ^ 2 * Real.exp (3 * c / 2 * T) * Real.exp (-(c / 2) * t) := by
        rw [mul_pow, ← Real.exp_natCast_mul]
        have : Real.exp (c * t) * Real.exp (↑(2 : ℕ) * (-(3 * c / 4) * (t - T))) =
            Real.exp (3 * c / 2 * T) * Real.exp (-(c / 2) * t) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
        calc _ = K₀ * r₁ ^ 2 * (Real.exp (c * t) *
              Real.exp (↑(2 : ℕ) * (-(3 * c / 4) * (t - T)))) := by ring
          _ = _ := by rw [this]; ring

/-- **The limit direction exists**: `e^{ct} γ(t)` converges. -/
theorem tendsto_lim (hS : SinkHyp f c r₁ K₀) (hf : Continuous (gradient f)) {γ : ℝ → E}
    (h : IsGradTraj f γ) {T : ℝ} (hT : 0 ≤ T) (hγT : ‖γ T‖ < r₁) :
    Tendsto (resc c γ) atTop (𝓝 (limUnder atTop (resc c γ))) := by
  refine tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (a := T)
    (fun t ht ↦ hasDerivAt_resc h (hT.trans_lt ht)) ?_
  have hint : IntegrableOn (fun t ↦ K₀ * r₁ ^ 2 * Real.exp (3 * c / 2 * T) *
      Real.exp (-(c / 2) * t)) (Ioi T) :=
    (exp_neg_integrableOn_Ioi T (half_pos hS.c_pos)).const_mul _
  refine Integrable.mono' hint ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    have hγc : ContinuousOn γ (Ioi T) := h.continuousOn.mono fun t ht ↦
      mem_Ici.2 (hT.trans (le_of_lt ht))
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
      ((hf.comp_continuousOn hγc).sub (continuousOn_const.smul hγc))).neg
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_
    rw [norm_neg]
    exact hS.norm_deriv_resc_le h hT hγT (le_of_lt ht)

/-- **Integrable-rate Grönwall at the sink**: the limit-direction map expands distances by at most
the factor `e^{4K₀r₁/(3c)}` after the common entrance time `T`. -/
theorem lim_antilipschitz (hS : SinkHyp f c r₁ K₀) (hf : Continuous (gradient f))
    {γ₁ γ₂ : ℝ → E} (h₁ : IsGradTraj f γ₁) (h₂ : IsGradTraj f γ₂) {T : ℝ} (hT : 0 ≤ T)
    (hγ₁ : ‖γ₁ T‖ < r₁) (hγ₂ : ‖γ₂ T‖ < r₁) :
    Real.exp (-(4 * K₀ * r₁ / (3 * c))) * (Real.exp (c * T) * ‖γ₁ T - γ₂ T‖) ≤
      ‖limUnder atTop (resc c γ₁) - limUnder atTop (resc c γ₂)‖ := by
  have hc := hS.c_pos
  set A : ℝ → ℝ := fun t ↦ -(4 * K₀ * r₁ / (3 * c)) * Real.exp (-(3 * c / 4) * (t - T))
  set r : ℝ → ℝ := fun t ↦ K₀ * r₁ * Real.exp (-(3 * c / 4) * (t - T))
  have hA' : ∀ t, HasDerivAt A (r t) t := fun t ↦ by
    have := ((((hasDerivAt_id t).sub_const T).const_mul (-(3 * c / 4))).exp.const_mul
      (-(4 * K₀ * r₁ / (3 * c))))
    convert this using 1
    · rfl
    show K₀ * r₁ * Real.exp (-(3 * c / 4) * (t - T)) = _
    simp only [id, mul_one]
    field_simp
  have hz : ∀ t, T ≤ t → ‖resc c γ₁ T - resc c γ₂ T‖ * Real.exp (A T - A t) ≤
      ‖resc c γ₁ t - resc c γ₂ t‖ := by
    intro t ht
    refine gronwall_lower (z := fun s ↦ resc c γ₁ s - resc c γ₂ s)
      (z' := fun s ↦ -(Real.exp (c * s) • (gradient f (γ₁ s) - c • γ₁ s)) -
        -(Real.exp (c * s) • (gradient f (γ₂ s) - c • γ₂ s))) (r := r) ht ?_ ?_
      (fun s _ ↦ (hA' s).continuousAt.continuousWithinAt) (fun s _ ↦ hA' s) ?_
    · have hc₁ : ContinuousOn γ₁ (Icc T t) := h₁.continuousOn.mono fun s hs ↦ hT.trans hs.1
      have hc₂ : ContinuousOn γ₂ (Icc T t) := h₂.continuousOn.mono fun s hs ↦ hT.trans hs.1
      have he : Continuous fun s : ℝ ↦ Real.exp (c * s) := by fun_prop
      exact (he.continuousOn.smul hc₁).sub (he.continuousOn.smul hc₂)
    · intro s hs
      exact (hasDerivAt_resc h₁ (hT.trans_lt hs.1)).sub (hasDerivAt_resc h₂ (hT.trans_lt hs.1))
    · intro s hs
      have hTs : T ≤ s := hs.1.le
      set ρ := r₁ * Real.exp (-(3 * c / 4) * (s - T))
      have hρ0 : 0 ≤ ρ := mul_nonneg hS.r₁_pos.le (Real.exp_pos _).le
      have hρ1 : ρ ≤ r₁ := by
        have : Real.exp (-(3 * c / 4) * (s - T)) ≤ 1 :=
          Real.exp_le_one_iff.2 (by nlinarith)
        nlinarith [hS.r₁_pos]
      have hb := hS.lip ρ hρ0 hρ1 (γ₁ s)
        (by rw [mem_closedBall_zero_iff]; exact hS.trap_norm h₁ hT hγ₁ hTs)
        (γ₂ s) (by rw [mem_closedBall_zero_iff]; exact hS.trap_norm h₂ hT hγ₂ hTs)
      simp only [resc, neg_sub_neg, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      rw [norm_sub_rev] at hb
      calc Real.exp (c * s) * ‖gradient f (γ₂ s) - c • γ₂ s - (gradient f (γ₁ s) - c • γ₁ s)‖
          ≤ Real.exp (c * s) * (K₀ * ρ * ‖γ₁ s - γ₂ s‖) :=
            mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; simpa [norm_sub_rev] using hb)
              (Real.exp_pos _).le
        _ = r s * (Real.exp (c * s) * ‖γ₁ s - γ₂ s‖) := by simp only [r, ρ]; ring
  -- pass to the limit
  have hlim := ((hS.tendsto_lim hf h₁ hT hγ₁).sub (hS.tendsto_lim hf h₂ hT hγ₂)).norm
  have hge : ‖resc c γ₁ T - resc c γ₂ T‖ * Real.exp (-(4 * K₀ * r₁ / (3 * c))) ≤
      ‖limUnder atTop (resc c γ₁) - limUnder atTop (resc c γ₂)‖ := by
    refine ge_of_tendsto hlim (eventually_atTop.2 ⟨T, fun t ht ↦ le_trans ?_ (hz t ht)⟩)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    simp only [A, sub_self, mul_zero, Real.exp_zero, mul_one]
    have : 0 ≤ 4 * K₀ * r₁ / (3 * c) := by
      have := hS.K₀_nonneg; have := hS.r₁_pos; positivity
    nlinarith [Real.exp_pos (-(3 * c / 4) * (t - T)),
      Real.exp_le_one_iff.2 (show -(3 * c / 4) * (t - T) ≤ 0 by nlinarith)]
  have e : ‖resc c γ₁ T - resc c γ₂ T‖ = Real.exp (c * T) * ‖γ₁ T - γ₂ T‖ := by
    simp only [resc, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [e] at hge
  linarith

end SinkHyp

end MAIS05
