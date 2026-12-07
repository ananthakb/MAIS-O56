module

public import MAIS05Research.O56Refute.Capture

/-!
# `rem:T`(3): capture without weight decay (`λ = 0`)

Paper `o56.tex`, Remark `rem:T`(3) (*The case `λ = 0`*): "The same conclusion holds for every
gradient trajectory of `CE` from `U`. Such a trajectory exists for all `t ≥ 0` […]. Now
`r' = −∂_r CE`. Phase 1 applies on `[0, t₁]` with `t₁ = inf{t : r'(t) < 0}` and gives `γ̄ > 0`
there, so all margins are positive and `r' > 0` by Lemma `lem:euler`; if `t₁ < ∞`, then `r' > 0`
near `t₁`, contradicting its definition. So Phase 1 never ends."

`capture_lam_zero` formalizes the conclusion: under a margin barrier (W_ε) there is a nonempty
open `U` such that every gradient trajectory of `CE` (`crossEntropy .quad`, `= L₀`) starting in
`U` has, for all `t ≥ 0`, `θ(t) ≠ 0`, `γ̄(θ(t)) > 0` and `b_T(θ(t)) < ε` (the same conclusion as
`capture`, Theorem `thm:T`). The proof is the paper's: Phase 1 (`phase1`, valid for every `λ`)
never ends, because at a first time `t₁` with `r'(t₁) ≤ 0` Phase 1 on `[0, t₁]` gives `q_min > 0`,
hence `r'(t₁) = −⟪∇CE, θ⟫ > 0` (`fderiv_smoothedLoss_self_neg`, Lemma `lem:euler`).

**Differences from the remark.**
* The set `U` is produced by this theorem; the Lean statement does not assert that it is the same
  set as the one of `capture` (both are small balls around a far point `R φ*` of the barrier, but
  `capture` only states the existence of its `U`).
* The existence of global gradient trajectories of `CE` (the remark's second sentence) is not
  formalized: `Existence.lean` proves existence for `λ > 0` only (via coercivity of `L_λ`).
  The theorem is about every trajectory that exists.
* As in `capture`, the clause `θ(t)/‖θ(t)‖ ∈ int N` of `thm:T` is not part of the conclusion.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped Classical

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

variable {G : Type} [Group G] [Fintype G] [Nontrivial G] {m : ℕ}

/-- **`rem:T`(3) (the case `λ = 0`).** Under a margin barrier (W_ε) for `T` at width `m`, there is
a nonempty open set `U` such that every gradient trajectory of the cross-entropy `CE = L₀` with
`θ(0) ∈ U` satisfies, for every `t ≥ 0`, `θ(t) ≠ 0`, `γ̄(θ(t)) > 0` and `b_T(θ(t)) < ε`. -/
theorem capture_lam_zero {T : Set (G → ℂ)} {ε : ℝ} (hB : MarginBarrier G m T ε) :
    ∃ U : Set (Param G m), IsOpen U ∧ U.Nonempty ∧
      ∀ γ : ℝ → Param G m, IsGradTraj (crossEntropy .quad : Param G m → ℝ) γ → γ 0 ∈ U →
        ∀ t, 0 ≤ t → γ t ≠ 0 ∧ 0 < gammaBar (γ t) ∧ classWeight .quad (γ t) T < ε := by
  have hloss : (loss G .quad m 0 : Param G m → ℝ) = crossEntropy .quad := by
    funext θ; simp [loss]
  obtain ⟨N, φs, γb, hNc, hφs, ⟨δ, hδ, hball⟩, hγs, hbd, hcw⟩ := hB
  have hφ1 : ‖φs‖ = 1 := by simpa using hφs
  set g := max γb 0
  rw [gammaBar_of_norm_eq_one hφ1] at hγs
  have hg0 : 0 ≤ g := le_max_right _ _
  set S₀ := (g + qmin φs) / 2
  have hgS : g < S₀ := by simp only [S₀]; linarith
  have hSγ : S₀ < qmin φs := by simp only [S₀]; linarith
  have hS₀ : 0 < S₀ := by linarith
  have hn : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.one_lt_card
  set n := (Fintype.card G : ℝ)
  -- a far point `θs = R φs` with smoothed margin above `S₀`
  set M := n ^ 2 * (n - 1)
  have hn1 : 0 < n - 1 := by linarith
  have hM : 0 < M := mul_pos (by positivity) hn1
  have hcube : Tendsto (fun R : ℝ ↦ R ^ 3) atTop atTop := tendsto_pow_atTop three_ne_zero
  have ev1 : ∀ᶠ R : ℝ in atTop, M * Real.exp (-(R ^ 3 * qmin φs)) ≤ 1 := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hcube.atTop_mul_const (hS₀.trans hSγ))).const_mul M
    rw [mul_zero] at h
    exact h.eventually (ge_mem_nhds one_pos)
  have ev2 : ∀ᶠ R : ℝ in atTop, Real.log (2 * M) / R ^ 3 < qmin φs - S₀ := by
    have h := (tendsto_const_nhds (x := Real.log (2 * M))).div_atTop hcube
    exact h.eventually (gt_mem_nhds (by linarith))
  obtain ⟨R, hR1, hR2, hR3⟩ := (ev1.and (ev2.and (eventually_gt_atTop (1 : ℝ)))).exists
  have hR0 : 0 < R := one_pos.trans hR3
  set θs := R • φs
  have hθs : ‖θs‖ = R := by rw [norm_smul, hφ1, mul_one, Real.norm_of_nonneg hR0.le]
  have hθs0 : θs ≠ 0 := by rw [← norm_ne_zero_iff, hθs]; exact hR0.ne'
  have hqθs : qmin θs = R ^ 3 * qmin φs := qmin_smul hR0.le φs
  have hSθs : S₀ < smoothedMargin θs := by
    have h := smoothedMargin_ge (θ := θs) (by rw [hqθs]; exact hR1)
    rw [hqθs, hθs] at h
    have e : (R ^ 3 * qmin φs - Real.log (2 * (n ^ 2 * (n - 1)))) / R ^ 3 =
        qmin φs - Real.log (2 * M) / R ^ 3 := by
      rw [show 2 * (n ^ 2 * (n - 1)) = 2 * M from rfl]
      field_simp
    rw [e] at h
    linarith
  -- the open set `U`: a small ball around `θs`
  have hnormz : ContinuousAt (fun θ : Param G m ↦ ‖θ‖⁻¹ • θ) θs :=
    (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hθs0)).smul continuousAt_id
  have hφθs : ‖θs‖⁻¹ • θs = φs := by
    rw [hθs, smul_smul, inv_mul_cancel₀ hR0.ne', one_smul]
  have evU : ∀ᶠ θ in 𝓝 θs, θ ≠ 0 ∧ S₀ < smoothedMargin θ ∧ ‖θ‖⁻¹ • θ ∈ Metric.ball φs δ := by
    have a5 : ‖θs‖⁻¹ • θs ∈ Metric.ball φs δ := by rw [hφθs]; exact Metric.mem_ball_self hδ
    have e1 : ∀ᶠ θ in 𝓝 θs, θ ≠ 0 := isOpen_ne.mem_nhds hθs0
    have e4 : ∀ᶠ θ in 𝓝 θs, S₀ < smoothedMargin θ :=
      (continuousAt_smoothedMargin hθs0).eventually (lt_mem_nhds hSθs)
    have e5 : ∀ᶠ θ in 𝓝 θs, ‖θ‖⁻¹ • θ ∈ Metric.ball φs δ :=
      hnormz.eventually (Metric.isOpen_ball.mem_nhds a5)
    exact e1.and (e4.and e5)
  obtain ⟨δ', hδ', hU⟩ := Metric.eventually_nhds_iff.1 evU
  refine ⟨Metric.ball θs δ', Metric.isOpen_ball, ⟨θs, Metric.mem_ball_self hδ'⟩,
    fun γ hγCE h0 ↦ ?_⟩
  have hγ : IsGradTraj (loss G .quad m 0) γ := by rw [hloss]; exact hγCE
  obtain ⟨hθ0', hU4, hU5⟩ := hU h0
  -- Phase 1 on `[0, T]` while `r' ≥ 0`: safe inequality and `S ≥ S₀`
  have phase1' : ∀ T, 0 ≤ T → (∀ t ∈ Ioo 0 T, 0 ≤ radialRate 0 (γ t)) →
      ∀ t ∈ Icc 0 T, ‖γ t‖ ^ 3 * g < qmin (γ t) ∧ γ t ≠ 0 := by
    intro T hT hr t ht
    obtain ⟨h1, h2⟩ := phase1 hγ hθ0' hT hr t ht
    have hne : γ t ≠ 0 := by
      rw [← norm_pos_iff]; exact (norm_pos_iff.2 hθ0').trans_le h1
    exact ⟨safe_of_smoothedMargin hne hgS (hU4.le.trans h2), hne⟩
  -- `r' > 0` wherever `q_min > 0` (Lemma `lem:euler`)
  have hrate : ∀ x : Param G m, 0 < qmin x → 0 < radialRate 0 x := by
    intro x hx
    have h := fderiv_smoothedLoss_self_neg hx
    rw [fderiv_smoothedLoss_apply] at h
    rw [radialRate_eq]
    have : inner ℝ (gradient (crossEntropy .quad : Param G m → ℝ) x) x < 0 := by
      by_contra h'
      push Not at h'
      have : 0 ≤ n ^ 2 * inner ℝ (gradient (crossEntropy .quad : Param G m → ℝ) x) x :=
        mul_nonneg (by positivity) h'
      linarith
    linarith
  -- Phase 1 never ends
  have hall : ∀ t, 0 < t → 0 ≤ radialRate 0 (γ t) := by
    by_contra hall
    push Not at hall
    obtain ⟨t, ht, hneg⟩ := hall
    set f := fun s ↦ radialRate 0 (γ s)
    have hfc : ContinuousOn f (Ici 0) :=
      (continuous_radialRate 0).comp_continuousOn hγ.continuousOn
    set A := Icc 0 t ∩ f ⁻¹' Iic 0
    have hAc : IsClosed A :=
      (hfc.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hAne : A.Nonempty := ⟨t, ⟨ht.le, le_rfl⟩, hneg.le⟩
    have hAb : BddBelow A := ⟨0, fun s hs ↦ hs.1.1⟩
    set t₁ := sInf A
    have ht₁A : t₁ ∈ A := hAc.csInf_mem hAne hAb
    have hpos : ∀ s ∈ Ico 0 t₁, 0 < f s := by
      intro s hs
      by_contra h
      push Not at h
      have : t₁ ≤ s := csInf_le hAb ⟨⟨hs.1, hs.2.le.trans ht₁A.1.2⟩, h⟩
      linarith [hs.2]
    obtain ⟨hsafe₁, hne₁⟩ := phase1' t₁ ht₁A.1.1 (fun s hs ↦ (hpos s ⟨hs.1.le, hs.2⟩).le) t₁
      ⟨ht₁A.1.1, le_rfl⟩
    have hq₁ : 0 < qmin (γ t₁) :=
      lt_of_le_of_lt (mul_nonneg (pow_nonneg (norm_nonneg _) 3) hg0) hsafe₁
    have := hrate _ hq₁
    have h₁ : f t₁ ≤ 0 := ht₁A.2
    simp only [f] at h₁
    linarith
  have hsafe : ∀ t, 0 ≤ t → ‖γ t‖ ^ 3 * g < qmin (γ t) := fun t ht ↦
    (phase1' t ht (fun s hs ↦ hall s hs.1) t ⟨ht, le_rfl⟩).1
  -- consequences (as in `capture`)
  have hne : ∀ t, 0 ≤ t → γ t ≠ 0 := by
    intro t ht h
    have := hsafe t ht
    rw [h, qmin_zero, norm_zero] at this
    simp at this
  have hγbar : ∀ t, 0 ≤ t → g < gammaBar (‖γ t‖⁻¹ • γ t) := by
    intro t ht
    have hpos : 0 < ‖γ t‖ ^ 3 := pow_pos (norm_pos_iff.2 (hne t ht)) 3
    rw [gammaBar_of_norm_eq_one (norm_normalize (hne t ht)), qmin_normalize (γ t),
      lt_div_iff₀ hpos, mul_comm]
    exact hsafe t ht
  -- connectedness: `θ(t)/‖θ(t)‖` stays in `N`
  set φ := fun t ↦ ‖γ t‖⁻¹ • γ t
  have hφc : ContinuousOn φ (Ici 0) := by
    intro t ht
    have hγc := hγ.continuousOn t ht
    exact ((hγc.norm.inv₀ (norm_ne_zero_iff.2 (hne t ht))).smul hγc)
  have hpre := isPreconnected_Ici.image φ hφc
  have hsub : φ '' Ici 0 ⊆ N ∪ closure (Metric.sphere 0 1 \ N) := by
    rintro _ ⟨t, ht, rfl⟩
    by_cases h : φ t ∈ N
    · exact Or.inl h
    · refine Or.inr (subset_closure ⟨?_, h⟩)
      simp [φ, norm_normalize (hne t ht)]
  have hdisj : φ '' Ici 0 ∩ (N ∩ closure (Metric.sphere 0 1 \ N)) = ∅ := by
    ext y
    simp only [mem_inter_iff, mem_image, mem_empty_iff_false, iff_false, not_and]
    rintro ⟨t, ht, rfl⟩ hN hcl
    have h1 := hbd _ ⟨hN, hcl⟩
    have h2 := hγbar t ht
    have : γb ≤ g := le_max_left _ _
    linarith
  have hφ0N : φ 0 ∈ N := by
    refine hball ⟨?_, hU5⟩
    simp [φ, norm_normalize hθ0']
  have hinN : φ '' Ici 0 ⊆ N := by
    rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hpre) _ _ hNc isClosed_closure hsub
      hdisj with h | h
    · exact h
    · exfalso
      have : φ 0 ∈ φ '' Ici 0 ∩ (N ∩ closure (Metric.sphere 0 1 \ N)) :=
        ⟨mem_image_of_mem φ (mem_Ici.2 le_rfl), hφ0N, h (mem_image_of_mem φ (mem_Ici.2 le_rfl))⟩
      rw [hdisj] at this
      exact this
  intro t ht
  refine ⟨hne t ht, ?_, ?_⟩
  · have hpos : 0 < ‖γ t‖ ^ 3 := pow_pos (norm_pos_iff.2 (hne t ht)) 3
    exact div_pos (lt_of_le_of_lt (by positivity) (hsafe t ht)) hpos
  · have hcw' := hcw (φ t) (hinN (mem_image_of_mem φ ht)) (hg0.trans_lt (hγbar t ht))
    have e : γ t = ‖γ t‖ • φ t := by
      simp only [φ, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hne t ht)), one_smul]
    rw [e, classWeight_smul (norm_pos_iff.2 (hne t ht))]
    exact hcw'

end O56

end MAIS05
