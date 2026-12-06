module

public import MAIS05Research.KeySet

/-!
# Milestone 5: the gradient flow of `L_λ` (`σ = x²`, `λ > 0`) and its limit-direction map

Throughout, `Φ` is any family of gradient-flow trajectories of `L_λ` with `Φ 0 θ₀ = θ₀`
(`IsGradFlow`); every measurable selection of Clarke trajectories is one
(`TrainingSelection.isGradFlow`, milestone 1).

* `IsGradTraj.norm_le_loss`: coercivity bounds trajectories, `‖θ(t)‖ ≤ L_λ(θ₀)/λ + 1`;
* `IsGradFlow.local_lip`: on `[0, T]`, nearby trajectories separate at most and at least
  exponentially (Grönwall forwards and backwards); hence `Φ T` is continuous
  (`IsGradFlow.continuous`);
* `IsGradFlow.local_antilip`: the limit-direction map `θ₀ ↦ lim e^{2λt} θ(t)` (`limDir`) is locally
  antilipschitz on the basin of `0` (`basin`);
* `IsGradFlow.volume_badSet`: the set of initial points that die (`θ(t) → 0`) along a direction
  with zero centred logits is Lebesgue-null;
* `IsGradFlow.exists_tendsto_smul`: under `LojasiewiczConvergence`, outside that set some positive
  rescaling of `θ(t)` converges to a point with nonzero centred logits.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set

namespace MAIS05

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma contDiff_one_gradient {f : E → ℝ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (gradient f) := by
  have : gradient f = fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x) := rfl
  rw [this]
  exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp
    (hf.fderiv_right (m := 1) (by norm_num))

end General

variable {G : Type} [Group G] [Fintype G] {m : ℕ} {lam : ℝ}

/-- **Łojasiewicz convergence for `L_λ` (`σ = x²`)**, taken as a hypothesis: every bounded
gradient-flow trajectory of the (real-analytic) loss converges. This is Łojasiewicz's theorem
(Łojasiewicz 1984; Absil–Mahony–Andrews 2005, Thm 2.2), which is not in Mathlib. -/
def LojasiewiczConvergence (G : Type) [Group G] [Fintype G] (m : ℕ) (lam : ℝ) : Prop :=
  ∀ γ : ℝ → Param G m, IsGradTraj (loss G .quad m lam) γ → Bornology.IsBounded (γ '' Ici 0) →
    ∃ x, Tendsto γ atTop (𝓝 x)

lemma exists_lipschitz_gradient_loss (lam R : ℝ) :
    ∃ K, LipschitzOnWith K (gradient (loss G .quad m lam)) (Metric.closedBall 0 R) :=
  (contDiff_one_gradient (contDiff_loss (n := 2) lam)).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)

lemma norm_le_of_loss_le (hlam : 0 < lam) {θ : Param G m} {M : ℝ}
    (h : loss G .quad m lam θ ≤ M) : ‖θ‖ ≤ M / lam + 1 := by
  have h1 := loss_ge .quad m lam θ
  have h2 : ‖θ‖ ^ 2 ≤ M / lam := by rw [le_div_iff₀ hlam]; linarith
  nlinarith [sq_nonneg (‖θ‖ - 1)]

lemma IsGradTraj.norm_le_loss (hlam : 0 < lam) {γ : ℝ → Param G m}
    (h : IsGradTraj (loss G .quad m lam) γ) {t : ℝ} (ht : 0 ≤ t) :
    ‖γ t‖ ≤ loss G .quad m lam (γ 0) / lam + 1 :=
  norm_le_of_loss_le hlam (h.le_initial (contDiff_loss (n := 1) lam) ht)

variable (lam) in
/-- A family of gradient-flow trajectories of `L_λ` indexed by the initial point. -/
structure IsGradFlow (Φ : ℝ → Param G m → Param G m) : Prop where
  init : ∀ θ₀, Φ 0 θ₀ = θ₀
  traj : ∀ θ₀, IsGradTraj (loss G .quad m lam) (fun t ↦ Φ t θ₀)

lemma TrainingSelection.isGradFlow {Φ : ℝ → Param G m → Param G m}
    (h : TrainingSelection G .quad m lam Φ) : IsGradFlow lam Φ :=
  ⟨h.init, fun θ₀ ↦ (h.traj θ₀).isGradTraj (contDiff_loss (n := 1) lam)⟩

namespace IsGradFlow

variable {Φ : ℝ → Param G m → Param G m}

/-- Grönwall on `[0, T]` for trajectories starting near `θ*`. -/
theorem local_lip (hlam : 0 < lam) (hΦ : IsGradFlow lam Φ) (θs : Param G m) {T : ℝ}
    (hT : 0 ≤ T) : ∃ K : ℝ, ∀ a ∈ Metric.closedBall θs 1, ∀ b ∈ Metric.closedBall θs 1,
      ‖Φ T a - Φ T b‖ ≤ ‖a - b‖ * Real.exp (K * T) ∧
        ‖a - b‖ * Real.exp (-(K * T)) ≤ ‖Φ T a - Φ T b‖ := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall θs 1).exists_bound_of_continuousOn
    (contDiff_loss (G := G) (m := m) (n := 0) lam).continuous.continuousOn
  set R := M / lam + 1
  obtain ⟨K, hK⟩ := exists_lipschitz_gradient_loss (G := G) (m := m) lam R
  have hin : ∀ a ∈ Metric.closedBall θs 1, ∀ t ∈ Icc 0 T, Φ t a ∈ Metric.closedBall 0 R := by
    intro a ha t ht
    rw [mem_closedBall_zero_iff]
    have h1 := (hΦ.traj a).norm_le_loss hlam ht.1
    simp only [hΦ.init] at h1
    refine h1.trans ?_
    have : loss G .quad m lam a ≤ M := (le_abs_self _).trans (hM a ha)
    have := div_le_div_of_nonneg_right this hlam.le
    linarith
  refine ⟨K, fun a ha b hb ↦ ?_⟩
  have := (hΦ.traj a).dist_le (hΦ.traj b) hK hT (hin a ha) (hin b hb)
  simpa [hΦ.init] using this

theorem continuous (hlam : 0 < lam) (hΦ : IsGradFlow lam Φ) {T : ℝ} (hT : 0 ≤ T) :
    Continuous (Φ T) := by
  refine continuous_iff_continuousAt.2 fun θs ↦ ?_
  obtain ⟨K, hK⟩ := hΦ.local_lip hlam θs hT
  refine continuousAt_of_locally_lipschitz one_pos (Real.exp (K * T)) fun y hy ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, mul_comm]
  exact (hK y (Metric.mem_closedBall.2 hy.le) θs (Metric.mem_closedBall_self zero_le_one)).1

/-- The basin of attraction of the origin. -/
def basin (Φ : ℝ → Param G m → Param G m) : Set (Param G m) :=
  {θ₀ | Tendsto (fun t ↦ Φ t θ₀) atTop (𝓝 0)}

variable (lam) in
/-- The limit-direction map `θ₀ ↦ lim_{t→∞} e^{2λt} θ(t)` (meaningful on the basin of `0`). -/
def limDir (Φ : ℝ → Param G m → Param G m) (θ₀ : Param G m) : Param G m :=
  limUnder atTop (SinkHyp.resc (2 * lam) fun t ↦ Φ t θ₀)

omit [Group G] in
lemma exists_entrance {r₁ : ℝ} (hr₁ : 0 < r₁) {θ₀ : Param G m} (h : θ₀ ∈ basin Φ) :
    ∃ T, 0 ≤ T ∧ ‖Φ T θ₀‖ < r₁ := by
  have := (tendsto_zero_iff_norm_tendsto_zero.1 h).eventually (gt_mem_nhds hr₁)
  obtain ⟨T, hT⟩ := eventually_atTop.1 this
  exact ⟨max T 0, le_max_right _ _, hT _ (le_max_left _ _)⟩

/-- **Milestone 5.** The limit-direction map is locally antilipschitz on the basin of `0`. -/
theorem local_antilip (hlam : 0 < lam) (hΦ : IsGradFlow lam Φ) {r₁ K₀ : ℝ}
    (hS : SinkHyp (loss G .quad m lam) (2 * lam) r₁ K₀) {θs : Param G m} (hθ : θs ∈ basin Φ) :
    ∃ U ∈ 𝓝 θs, ∃ κ > 0, ∀ a ∈ U, ∀ b ∈ U, κ * ‖a - b‖ ≤ ‖limDir lam Φ a - limDir lam Φ b‖ := by
  obtain ⟨T, hT0, hT⟩ := exists_entrance hS.r₁_pos hθ
  obtain ⟨K, hK⟩ := hΦ.local_lip hlam θs hT0
  have hcont := (hΦ.continuous hlam hT0).continuousAt (x := θs)
  set U := Φ T ⁻¹' Metric.ball 0 r₁ ∩ Metric.closedBall θs 1
  have hU : U ∈ 𝓝 θs := inter_mem (hcont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds
    (by simpa using hT))) (Metric.closedBall_mem_nhds θs one_pos)
  set M := 4 * K₀ * r₁ / (3 * (2 * lam))
  refine ⟨U, hU, Real.exp (-M) * Real.exp (2 * lam * T) * Real.exp (-(K * T)), by positivity,
    fun a ha b hb ↦ ?_⟩
  have ha' : ‖Φ T a‖ < r₁ := by simpa using ha.1
  have hb' : ‖Φ T b‖ < r₁ := by simpa using hb.1
  have h1 := hS.lim_antilipschitz (continuous_gradient_loss lam) (hΦ.traj a) (hΦ.traj b) hT0
    ha' hb'
  have h2 := (hK a ha.2 b hb.2).2
  calc Real.exp (-M) * Real.exp (2 * lam * T) * Real.exp (-(K * T)) * ‖a - b‖
      = Real.exp (-M) * (Real.exp (2 * lam * T) * (‖a - b‖ * Real.exp (-(K * T)))) := by ring
    _ ≤ Real.exp (-M) * (Real.exp (2 * lam * T) * ‖Φ T a - Φ T b‖) := by gcongr
    _ ≤ _ := h1

/-- The set of initial points whose trajectory dies along a direction with zero centred logits. -/
def badSet (lam : ℝ) (Φ : ℝ → Param G m → Param G m) : Set (Param G m) :=
  basin Φ ∩ limDir lam Φ ⁻¹' {v | centeredLogit .quad v = 0}

/-- The bad set is Lebesgue-null (nontrivial `G`, `m ≥ 1`). -/
theorem volume_badSet (hlam : 0 < lam) (hΦ : IsGradFlow lam Φ) (hG : 2 ≤ Fintype.card G)
    (hm : 0 < m) : volume (badSet lam Φ) = 0 := by
  obtain ⟨r₁, K₀, hS⟩ := sinkHyp_loss (G := G) (m := m) hlam
  exact measure_inter_preimage_null_of_antilipschitzOn volume
    (fun _ hx ↦ hΦ.local_antilip hlam hS hx) (volume_centeredLogit_eq_zero hG hm)

/-- **Per-trajectory convergence.** Under Łojasiewicz convergence, for `θ₀` outside the bad set a
positive rescaling of `θ(t)` converges to a point with nonzero centred logits: the limit `θ_∞`
itself if `θ_∞ ≠ 0` (a critical point, milestone 3), and the limit direction otherwise. -/
theorem exists_tendsto_smul (hlam : 0 < lam) (hLoj : LojasiewiczConvergence G m lam)
    (hΦ : IsGradFlow lam Φ) {θ₀ : Param G m} (hθ₀ : θ₀ ∉ badSet lam Φ) :
    ∃ Λ, centeredLogit .quad Λ ≠ 0 ∧ ∃ c : ℝ → ℝ, (∀ t, 0 < c t) ∧
      Tendsto (fun t ↦ c t • Φ t θ₀) atTop (𝓝 Λ) := by
  have hbdd : Bornology.IsBounded ((fun t ↦ Φ t θ₀) '' Ici 0) := by
    refine (Metric.isBounded_closedBall (x := (0 : Param G m))
      (r := loss G .quad m lam θ₀ / lam + 1)).subset ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [mem_closedBall_zero_iff]
    simpa [hΦ.init] using (hΦ.traj θ₀).norm_le_loss hlam ht
  obtain ⟨x, hx⟩ := hLoj _ (hΦ.traj θ₀) hbdd
  by_cases hx0 : x = 0
  · subst hx0
    obtain ⟨r₁, K₀, hS⟩ := sinkHyp_loss (G := G) (m := m) hlam
    obtain ⟨T, hT0, hT⟩ := exists_entrance hS.r₁_pos (Φ := Φ) hx
    refine ⟨limDir lam Φ θ₀, fun h ↦ hθ₀ ⟨hx, h⟩, fun t ↦ Real.exp (2 * lam * t),
      fun t ↦ Real.exp_pos _, ?_⟩
    exact hS.tendsto_lim (continuous_gradient_loss lam) (hΦ.traj θ₀) hT0 hT
  · have hcrit := (hΦ.traj θ₀).gradient_eq_zero_of_tendsto (continuous_gradient_loss lam) hx
    refine ⟨x, fun h ↦ hx0 (eq_zero_of_isCritical_of_centeredLogit_eq_zero hlam hcrit h),
      fun _ ↦ 1, fun _ ↦ one_pos, by simpa using hx⟩

end IsGradFlow

end MAIS05
