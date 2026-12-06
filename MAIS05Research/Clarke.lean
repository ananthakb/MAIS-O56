module

public import MAIS05.Exclusive

/-!
# Milestone 1: Clarke trajectories of `C¹` functions are gradient-flow trajectories

For a `C¹` function `f` on a real inner product space, the Clarke generalized directional
derivative is the ordinary directional derivative (`clarkeDirDeriv_eq`), so the Clarke
subdifferential is the singleton `{∇f(x)}` (Clarke 1983, Prop. 2.2.4; here
`mem_clarkeSubdiff_iff`).

Consequently a Clarke trajectory (`MAIS05.IsClarkeTrajectory`, integral form) is exactly a
classical solution of `γ' = -∇f(γ)` on `[0, ∞)` (`IsClarkeTrajectory.isGradTraj`,
`IsGradTraj.isClarkeTrajectory`). Here `IsGradTraj f γ` asks for the derivative within
`[0, ∞)` at every `t ≥ 0` (a two-sided derivative for `t > 0`, a right derivative at `0`).
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics

namespace MAIS05

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A classical gradient-flow trajectory of `f` on `[0, ∞)`: `γ'(t) = -∇f(γ(t))` for `t ≥ 0`,
the derivative being taken within `[0, ∞)`. -/
def IsGradTraj (f : E → ℝ) (γ : ℝ → E) : Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt γ (-gradient f (γ t)) (Ici 0) t

lemma IsGradTraj.continuousOn {f : E → ℝ} {γ : ℝ → E} (h : IsGradTraj f γ) :
    ContinuousOn γ (Ici 0) := fun t ht ↦ (h t ht).continuousWithinAt

lemma IsGradTraj.hasDerivAt {f : E → ℝ} {γ : ℝ → E} (h : IsGradTraj f γ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt γ (-gradient f (γ t)) t :=
  (h t ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Time shift of a gradient trajectory. -/
lemma IsGradTraj.shift {f : E → ℝ} {γ : ℝ → E} (h : IsGradTraj f γ) {T : ℝ} (hT : 0 ≤ T) :
    IsGradTraj f (fun t ↦ γ (t + T)) := by
  intro t ht
  have h1 := h (t + T) (by linarith)
  have h2 : HasDerivWithinAt (fun s ↦ s + T) 1 (Ici 0) t := (hasDerivAt_add_const_iff T |>.2
    (hasDerivAt_id t)).hasDerivWithinAt
  simpa [Function.comp_def] using
    h1.scomp t h2 (fun s hs ↦ by simp only [mem_Ici] at hs ⊢; linarith)

/-! ## The Clarke directional derivative of a strictly differentiable function -/

omit [CompleteSpace E] in
/-- For `f` strictly differentiable at `x` with derivative `f'`, the difference quotients
`(f(y + s v) - f(y)) / s` tend to `f' v` as `y → x`, `s ↓ 0`. -/
lemma tendsto_diffQuot_of_hasStrictFDerivAt {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E}
    (hf : HasStrictFDerivAt f f' x) (v : E) :
    Tendsto (fun p : E × ℝ ↦ (f (p.1 + p.2 • v) - f p.1) / p.2) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ))
      (𝓝 (f' v)) := by
  have hlim : Tendsto (fun p : E × ℝ ↦ (p.1 + p.2 • v, p.1)) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (x, x)) := by
    have h1 : 𝓝 x ×ˢ 𝓝[>] (0 : ℝ) ≤ 𝓝 (x, 0) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mono le_rfl nhdsWithin_le_nhds
    have h2 : Continuous fun p : E × ℝ ↦ (p.1 + p.2 • v, p.1) := by fun_prop
    simpa using (h2.tendsto (x, 0)).mono_left h1
  have ho := (hasStrictFDerivAt_iff_isLittleO.1 hf).comp_tendsto hlim
  have ho' : (fun p : E × ℝ ↦ f (p.1 + p.2 • v) - f p.1 - p.2 * f' v) =o[𝓝 x ×ˢ 𝓝[>] (0 : ℝ)]
      (fun p : E × ℝ ↦ p.2) := by
    have h3 : (fun p : E × ℝ ↦ (p.1 + p.2 • v) - p.1) =O[𝓝 x ×ˢ 𝓝[>] (0 : ℝ)]
        (fun p : E × ℝ ↦ p.2) := by
      refine IsBigO.of_bound ‖v‖ (Eventually.of_forall fun p ↦ ?_)
      simp [norm_smul, mul_comm]
    refine (ho.trans_isBigO h3).congr_left fun p ↦ ?_
    simp [Function.comp, map_smul, smul_eq_mul]
  have ht := ho'.tendsto_div_nhds_zero
  have hpos : ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ), p.2 ∈ Ioi (0 : ℝ) :=
    (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).prod_inr (𝓝 x)
  have := ht.add_const (f' v)
  rw [zero_add] at this
  refine this.congr' (hpos.mono fun p hp ↦ ?_)
  have hp' : p.2 ≠ 0 := (mem_Ioi.1 hp).ne'
  field_simp
  ring

omit [CompleteSpace E] in
/-- For `f` strictly differentiable at `x`, `f°(x; v) = f'(x) v`. -/
lemma clarkeDirDeriv_eq {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E} (hf : HasStrictFDerivAt f f' x)
    (v : E) : clarkeDirDeriv f x v = ((f' v : ℝ) : EReal) :=
  ((continuous_coe_real_ereal.tendsto _).comp (tendsto_diffQuot_of_hasStrictFDerivAt hf v)).limsup_eq

/-- **Clarke 1983, Prop. 2.2.4.** If `f` is strictly differentiable at `x`, its Clarke
subdifferential at `x` is `{∇f(x)}`. -/
lemma mem_clarkeSubdiff_iff {f : E → ℝ} {x : E} (hf : HasStrictFDerivAt f (fderiv ℝ f x) x)
    {ξ : E} : ξ ∈ clarkeSubdiff f x ↔ ξ = gradient f x := by
  have key : ∀ v, (inner ℝ (gradient f x) v : ℝ) = fderiv ℝ f x v := fun v ↦ by
    simp [gradient, InnerProductSpace.toDual_symm_apply]
  constructor
  · intro h
    have hle : ∀ v, inner ℝ ξ v ≤ inner ℝ (gradient f x) v := fun v ↦ by
      have := h v
      rw [clarkeDirDeriv_eq hf, EReal.coe_le_coe_iff] at this
      rwa [key]
    refine ext_inner_right ℝ fun v ↦ le_antisymm (hle v) ?_
    have := hle (-v)
    simp only [inner_neg_right] at this
    linarith
  · rintro rfl v
    rw [clarkeDirDeriv_eq hf, key]

omit [CompleteSpace E] in
/-- A `C¹` function is strictly differentiable everywhere. -/
lemma hasStrictFDerivAt_of_contDiff {f : E → ℝ} (hf : ContDiff ℝ 1 f) (x : E) :
    HasStrictFDerivAt f (fderiv ℝ f x) x :=
  hf.contDiffAt.hasStrictFDerivAt ((hf.differentiable one_ne_zero) x).hasFDerivAt one_ne_zero

lemma continuous_gradient_of_contDiff {f : E → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (gradient f) := by
  have : gradient f = fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x) := rfl
  rw [this]
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

/-! ## Clarke trajectories versus gradient-flow trajectories -/

/-- The velocity field of a trajectory continued to negative times by its value at `0`. -/
def gradVel (f : E → ℝ) (γ : ℝ → E) (s : ℝ) : E := -gradient f (γ (max s 0))

lemma continuous_gradVel {f : E → ℝ} (hf : ContDiff ℝ 1 f) {γ : ℝ → E}
    (hγ : ContinuousOn γ (Ici 0)) : Continuous (gradVel f γ) := by
  have h1 : Continuous fun s : ℝ ↦ γ (max s 0) :=
    hγ.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
  exact ((continuous_gradient_of_contDiff hf).comp h1).neg

/-- **Milestone 1.** For a `C¹` function, every Clarke trajectory (integral form) is a classical
gradient-flow trajectory on `[0, ∞)`. -/
theorem IsClarkeTrajectory.isGradTraj {f : E → ℝ} (hf : ContDiff ℝ 1 f) {γ : ℝ → E}
    (h : IsClarkeTrajectory f γ) : IsGradTraj f γ := by
  obtain ⟨g, hgi, hγ, hae⟩ := h
  -- `γ` is continuous on `[0, ∞)`
  have hcont : ContinuousOn γ (Ici 0) := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := ht
    have hle : (0 : ℝ) ≤ t + 1 := by linarith
    have hI : IntegrableOn g (uIcc 0 (t + 1)) := by
      rw [uIcc_of_le hle]
      exact hgi.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc
    have hc := intervalIntegral.continuousOn_primitive_interval hI
    rw [uIcc_of_le hle] at hc
    have hc' : ContinuousOn γ (Icc 0 (t + 1)) :=
      (continuousOn_const.add hc).congr fun s hs ↦ hγ s hs.1
    refine (hc' t ⟨ht0, by linarith⟩).mono_of_mem_nhdsWithin ?_
    rw [← Ici_inter_Iic]
    exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))
  -- `g = -∇f ∘ γ` a.e. on `[0, ∞)`
  have hgeq : ∀ᵐ s ∂(volume.restrict (Ici (0 : ℝ))), g s = gradVel f γ s := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Ici] with s hs hs0
    have := (mem_clarkeSubdiff_iff (hasStrictFDerivAt_of_contDiff hf _)).1 hs
    simp only [gradVel, max_eq_left (mem_Ici.1 hs0), ← this, neg_neg]
  have hγ' : ∀ t, 0 ≤ t → γ t = γ 0 + ∫ s in (0 : ℝ)..t, gradVel f γ s := by
    intro t ht
    rw [hγ t ht]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    rw [ae_restrict_iff' measurableSet_Ici] at hgeq
    filter_upwards [hgeq] with s hs hst
    rw [uIoc_of_le ht] at hst
    exact hs hst.1.le
  intro t ht
  have hd := (continuous_gradVel hf hcont).integral_hasStrictDerivAt 0 t
  have hd' : HasDerivWithinAt (fun u ↦ γ 0 + ∫ s in (0 : ℝ)..u, gradVel f γ s)
      (gradVel f γ t) (Ici 0) t := (hd.hasDerivAt.const_add _).hasDerivWithinAt
  have hv : gradVel f γ t = -gradient f (γ t) := by simp [gradVel, max_eq_left ht]
  rw [hv] at hd'
  exact hd'.congr (fun s hs ↦ hγ' s hs) (hγ' t ht)

/-- **Milestone 1, converse.** A classical gradient-flow trajectory of a `C¹` function is a
Clarke trajectory. -/
theorem IsGradTraj.isClarkeTrajectory {f : E → ℝ} (hf : ContDiff ℝ 1 f) {γ : ℝ → E}
    (h : IsGradTraj f γ) : IsClarkeTrajectory f γ := by
  have hc := continuous_gradVel hf h.continuousOn
  refine ⟨gradVel f γ, hc.locallyIntegrable.locallyIntegrableOn _, fun t ht ↦ ?_, ?_⟩
  · rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
      (h.continuousOn.mono Icc_subset_Ici_self) (fun s hs ↦ ?_)
      (hc.intervalIntegrable _ _)]
    · abel
    · have := (h.hasDerivAt hs.1).hasDerivWithinAt (s := Ioi s)
      simpa [gradVel, max_eq_left hs.1.le] using this
  · refine (ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ ?_
    simp only [gradVel, max_eq_left (mem_Ici.1 ht), neg_neg]
    exact (mem_clarkeSubdiff_iff (hasStrictFDerivAt_of_contDiff hf _)).2 rfl

theorem isClarkeTrajectory_iff_isGradTraj {f : E → ℝ} (hf : ContDiff ℝ 1 f) {γ : ℝ → E} :
    IsClarkeTrajectory f γ ↔ IsGradTraj f γ :=
  ⟨fun h ↦ h.isGradTraj hf, fun h ↦ h.isClarkeTrajectory hf⟩

end MAIS05
