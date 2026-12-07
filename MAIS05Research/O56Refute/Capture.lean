module

public import MAIS05Research.O56Refute.Phase

/-!
# O56 refutation, part 4: uniform capture (Theorem T)

`paper/o56.tex` §5.3–5.4 (Definition 5.5, Margin barrier; Theorem 5.6, Capture, called Theorem T in the
Lean docstrings), for any nontrivial finite group `G`, width `m` and set of characters `T`.

* `O56.MarginBarrier G m T ε` is the barrier hypothesis (W_ε) (Definition 5.5 of the paper): a closed
  set `N`, a point `φ*` of the unit sphere with a sphere-neighbourhood inside `N`, a bound `γ_∂` with
  `γ̄(φ*) > max(γ_∂, 0)` and `γ̄ ≤ γ_∂` on the relative boundary `N ∩ closure(sphere ∖ N)`
  (an empty boundary is allowed), and `b_T(φ) < ε` on `N ∩ {γ̄ > 0}`.
* `O56.capture` (**Theorem T**): under (W_ε) there are a nonempty open `U` and `λ₀ > 0` such that
  for every `λ ∈ (0, λ₀)`, every gradient trajectory of `L_λ` from `U` has, for all `t ≥ 0`,
  `θ(t) ≠ 0`, `γ̄(θ(t)) > 0` and `b_T(θ(t)) < ε`.
* `O56.capture_selection`: the same for every `TrainingSelection`: `T ∉ K_ε(Φ t θ₀)`.

The proof follows Appendix A.1 of the paper: Phase 1 (`phase1`) while `r' ≥ 0`, then the sublevel
barrier of `L_λ` from the first time `t₁` with `r'(t₁) = 0` (`phase2_real`). Both phases establish the "safe"
inequality `‖θ‖³ max(γ_∂, 0) < q_min(θ)`; a connectedness argument then keeps `θ/‖θ‖` in `N`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped Classical

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

variable {G : Type} [Group G] [Fintype G] [Nontrivial G] {m : ℕ}

variable (G) in
/-- **The margin barrier (W_ε)** for the class `T` at width `m`. -/
def MarginBarrier (m : ℕ) (T : Set (G → ℂ)) (ε : ℝ) : Prop :=
  ∃ (N : Set (Param G m)) (φs : Param G m) (γb : ℝ),
    IsClosed N ∧ φs ∈ Metric.sphere 0 1 ∧
    (∃ δ > 0, Metric.sphere 0 1 ∩ Metric.ball φs δ ⊆ N) ∧
    max γb 0 < gammaBar φs ∧
    (∀ φ ∈ N ∩ closure (Metric.sphere 0 1 \ N), gammaBar φ ≤ γb) ∧
    ∀ φ ∈ N, 0 < gammaBar φ → classWeight .quad φ T < ε

lemma gammaBar_of_norm_eq_one {φ : Param G m} (h : ‖φ‖ = 1) : gammaBar φ = qmin φ := by
  simp [gammaBar, h]

lemma qmin_normalize (x : Param G m) :
    qmin (‖x‖⁻¹ • x) = qmin x / ‖x‖ ^ 3 := by
  rw [qmin_smul (inv_nonneg.2 (norm_nonneg _)), inv_pow, inv_mul_eq_div]

lemma norm_normalize {x : Param G m} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

/-- `q_min > 0` makes `Dℒ(θ)θ < 0`. -/
lemma fderiv_smoothedLoss_self_neg {θ : Param G m} (h : 0 < qmin θ) :
    fderiv ℝ smoothedLoss θ θ < 0 := by
  rw [fderiv_smoothedLoss_self]
  have hpos : ∀ p : G × G, 0 < qexpSum θ p / (1 + expSum θ p) := by
    intro p
    refine div_pos ?_ (by linarith [expSum_nonneg θ p])
    obtain ⟨c, hc⟩ := rivals_nonempty (G := G) p
    exact Finset.sum_pos (fun c hc ↦ mul_pos (h.trans_le (qmin_le θ hc)) (Real.exp_pos _))
      ⟨c, hc⟩
  have := Finset.sum_pos (fun p (_ : p ∈ (Finset.univ : Finset (G × G))) ↦ hpos p)
    Finset.univ_nonempty
  linarith

/-- The "safe" inequality from a large smoothed margin. -/
lemma safe_of_smoothedMargin {x : Param G m} (hx : x ≠ 0) {S₀ g : ℝ} (hg : g < S₀)
    (hS : S₀ ≤ smoothedMargin x) : ‖x‖ ^ 3 * g < qmin x := by
  have h3 : 0 < ‖x‖ ^ 3 := pow_pos (norm_pos_iff.2 hx) 3
  have := pow_mul_smoothedMargin_le_qmin hx
  nlinarith

lemma radialRate_eq (lam : ℝ) (x : Param G m) :
    radialRate lam x =
      -inner ℝ (gradient (crossEntropy .quad : Param G m → ℝ) x) x - 2 * lam * ‖x‖ ^ 2 := by
  simp only [radialRate, velocity, inner_sub_right, inner_neg_right, inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm x]

/-- **Phase 2.** At a time `t₁` with `r'(t₁) = 0` and `S(θ(t₁)) ≥ S₀`, if `r₁ = ‖θ(t₁)‖` satisfies
the conclusion of `phase2_real`, then the trajectory stays safe after `t₁`. -/
lemma phase2 {lam : ℝ} (hlam : 0 < lam) {γ : ℝ → Param G m}
    (hγ : IsGradTraj (loss G .quad m lam) γ) {t₁ S₀ g : ℝ} (ht₁ : 0 ≤ t₁) (hS₀ : 0 < S₀)
    (hne : γ t₁ ≠ 0) (hrate : radialRate lam (γ t₁) = 0) (hS : S₀ ≤ smoothedMargin (γ t₁))
    (hx4 : 4 ≤ ‖γ t₁‖ ^ 3 * S₀)
    (hR : ∀ lam c : ℝ, 0 < lam →
      lam * ‖γ t₁‖ ^ 2 ≤ 3 / 2 * (Fintype.card G - 1 : ℝ) *
        (‖γ t₁‖ ^ 3 * S₀ * Real.exp (-(‖γ t₁‖ ^ 3 * S₀))) →
      c ≤ lam * ‖γ t₁‖ ^ 2 * (1 + 4 / (3 * (‖γ t₁‖ ^ 3 * S₀))) →
      ∀ ρ, 0 ≤ ρ → c < 1 / (Fintype.card G : ℝ) ^ 2 *
        Real.log (1 + Real.exp (-(ρ ^ 3 * g))) + lam * ρ ^ 2) :
    ∀ s, t₁ ≤ s → ‖γ s‖ ^ 3 * g < qmin (γ s) := by
  set θ₁ := γ t₁
  set r₁ := ‖θ₁‖
  set x := r₁ ^ 3 * S₀
  set n := (Fintype.card G : ℝ)
  have hn2 : 0 < n ^ 2 := by positivity
  have hS1 : 0 < smoothedMargin θ₁ := hS₀.trans_le hS
  -- `q₁ ≥ x ≥ 4`
  have hq₁ : x ≤ qmin θ₁ := by
    have := pow_mul_smoothedMargin_le_qmin hne
    have h3 : 0 ≤ r₁ ^ 3 := by positivity
    nlinarith
  -- `E_p ≤ Z < 1`
  have hE : ∀ p, expSum θ₁ p ≤ 1 := fun p ↦ (expSum_le_zeta θ₁ p).trans (zeta_lt_one hS1).le
  -- `−Dℒ(θ₁)θ₁ = 2λ|G|² r₁²`
  have hD : -fderiv ℝ smoothedLoss θ₁ θ₁ = n ^ 2 * (2 * lam * r₁ ^ 2) := by
    rw [fderiv_smoothedLoss_apply, real_inner_comm]
    rw [radialRate_eq, real_inner_comm] at hrate
    have : inner ℝ θ₁ (gradient (crossEntropy .quad : Param G m → ℝ) θ₁) = -(2 * lam * r₁ ^ 2) :=
      by linarith
    rw [this]; ring
  -- the bound on `λ`
  have hlamb : lam * r₁ ^ 2 ≤ 3 / 2 * (n - 1) * (x * Real.exp (-x)) := by
    have h1 := neg_fderiv_smoothedLoss_self_le θ₁ (by linarith)
    have h2 := mul_exp_neg_le (by linarith) hq₁
    rw [hD] at h1
    have hn1 : 0 ≤ n - 1 := by
      have : (1 : ℝ) ≤ n := Nat.one_le_cast.2 Fintype.card_pos
      linarith
    have h3 : 3 * (n ^ 2 * (n - 1)) * (qmin θ₁ * Real.exp (-qmin θ₁)) ≤
        3 * (n ^ 2 * (n - 1)) * (x * Real.exp (-x)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have : n ^ 2 * (2 * (lam * r₁ ^ 2)) ≤ n ^ 2 * (3 * (n - 1) * (x * Real.exp (-x))) := by
      nlinarith
    have := le_of_mul_le_mul_left this hn2
    linarith
  -- the bound on `c = L_λ(θ₁)`
  have hc : loss G .quad m lam θ₁ ≤ lam * r₁ ^ 2 * (1 + 4 / (3 * x)) := by
    have h1 := neg_fderiv_smoothedLoss_self_ge θ₁ (q := qmin θ₁) (by linarith)
      (fun p c hc ↦ qmin_le θ₁ hc) hE
    rw [hD, smoothedLoss_eq] at h1
    have hCE : crossEntropy .quad θ₁ ≤ lam * r₁ ^ 2 * (4 / (3 * x)) := by
      have hx0 : 0 < x := by linarith
      have h2 : 3 / 2 * x * crossEntropy .quad θ₁ ≤ 2 * lam * r₁ ^ 2 := by
        have hCE0 : 0 ≤ crossEntropy .quad θ₁ := by
          have := smoothedLoss_nonneg θ₁
          rw [smoothedLoss_eq] at this
          exact nonneg_of_mul_nonneg_right (by linarith) hn2
        have : 3 / 2 * x * crossEntropy .quad θ₁ ≤ 3 / 2 * qmin θ₁ * crossEntropy .quad θ₁ :=
          mul_le_mul_of_nonneg_right (by linarith) hCE0
        have h' : n ^ 2 * (3 / 2 * qmin θ₁ * crossEntropy .quad θ₁) ≤
            n ^ 2 * (2 * lam * r₁ ^ 2) := by linarith
        have := le_of_mul_le_mul_left h' hn2
        linarith
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      nlinarith
    unfold loss
    nlinarith
  -- the sublevel barrier
  intro s hs
  by_contra hns
  push Not at hns
  have hlow := loss_ge_of_qmin_le lam hns
  have hmono := hγ.le_initial (contDiff_loss (n := 1) lam) (t := s - t₁) (by linarith)
  have hmono' : loss G .quad m lam (γ s) ≤ loss G .quad m lam θ₁ :=
    hγ.antitoneOn (contDiff_loss (n := 1) lam) (mem_Ici.2 ht₁) (mem_Ici.2 (ht₁.trans hs)) hs
  have := hR lam _ hlam hlamb hc ‖γ s‖ (norm_nonneg _)
  linarith

/-- **Theorem T (uniform capture).** -/
theorem capture {T : Set (G → ℂ)} {ε : ℝ} (hB : MarginBarrier G m T ε) :
    ∃ U : Set (Param G m), IsOpen U ∧ U.Nonempty ∧ ∃ lam₀ > 0, ∀ lam ∈ Ioo 0 lam₀,
      ∀ γ : ℝ → Param G m, IsGradTraj (loss G .quad m lam) γ → γ 0 ∈ U → ∀ t, 0 ≤ t →
        γ t ≠ 0 ∧ 0 < gammaBar (γ t) ∧ classWeight .quad (γ t) T < ε := by
  obtain ⟨N, φs, γb, hNc, hφs, ⟨δ, hδ, hball⟩, hγs, hbd, hcw⟩ := hB
  have hφ1 : ‖φs‖ = 1 := by simpa using hφs
  have hφ0 : φs ≠ 0 := by rintro rfl; simp at hφ1
  set g := max γb 0
  rw [gammaBar_of_norm_eq_one hφ1] at hγs
  have hg0 : 0 ≤ g := le_max_right _ _
  set S₀ := (g + qmin φs) / 2
  have hgS : g < S₀ := by simp only [S₀]; linarith
  have hSγ : S₀ < qmin φs := by simp only [S₀]; linarith
  have hS₀ : 0 < S₀ := by linarith
  have hn : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.one_lt_card
  set n := (Fintype.card G : ℝ)
  obtain ⟨Rs, hRs0, hRs⟩ := phase2_real (N := n ^ 2) (K := 3 / 2 * (n - 1)) (by positivity) hg0 hgS
  -- the radius `R` of the initial point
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
  obtain ⟨R, hR1, hR2, hR3⟩ := (ev1.and (ev2.and (eventually_gt_atTop (max Rs 1)))).exists
  have hR0 : 0 < R := one_pos.trans (lt_of_le_of_lt (le_max_right _ _) hR3)
  have hRs' : Rs < R := lt_of_le_of_lt (le_max_left _ _) hR3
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
  -- the threshold `λ₀`
  set gCE := gradient (crossEntropy .quad : Param G m → ℝ)
  set P := -inner ℝ (gCE θs) θs
  have hP : 0 < P := by
    have h := fderiv_smoothedLoss_self_neg (θ := θs)
      (by rw [hqθs]; exact mul_pos (pow_pos hR0 3) (by linarith))
    rw [fderiv_smoothedLoss_apply] at h
    have : inner ℝ (gCE θs) θs < 0 := by
      by_contra h'
      push Not at h'
      have : 0 ≤ n ^ 2 * inner ℝ (gCE θs) θs := mul_nonneg (by positivity) h'
      linarith
    simp only [P]; linarith
  set lam₀ := P / (8 * R ^ 2)
  have hlam₀ : 0 < lam₀ := by positivity
  -- the open set `U`
  have hgc : Continuous gCE :=
    continuous_gradient_of_contDiff (contDiff_crossEntropy (G := G) (m := m) (n := 1))
  have hnormz : ContinuousAt (fun θ : Param G m ↦ ‖θ‖⁻¹ • θ) θs :=
    (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hθs0)).smul continuousAt_id
  have hφθs : ‖θs‖⁻¹ • θs = φs := by
    rw [hθs, smul_smul, inv_mul_cancel₀ hR0.ne', one_smul]
  have evU : ∀ᶠ θ in 𝓝 θs, Rs < ‖θ‖ ∧ ‖θ‖ ^ 2 < 2 * R ^ 2 ∧ P / 2 < -inner ℝ (gCE θ) θ ∧
      S₀ < smoothedMargin θ ∧ ‖θ‖⁻¹ • θ ∈ Metric.ball φs δ := by
    have a1 : Rs < ‖θs‖ := by rw [hθs]; exact hRs'
    have a2 : ‖θs‖ ^ 2 < 2 * R ^ 2 := by rw [hθs]; nlinarith
    have a5 : ‖θs‖⁻¹ • θs ∈ Metric.ball φs δ := by rw [hφθs]; exact Metric.mem_ball_self hδ
    have e1 : ∀ᶠ θ in 𝓝 θs, Rs < ‖θ‖ :=
      continuous_norm.continuousAt.eventually (lt_mem_nhds a1)
    have e2 : ∀ᶠ θ in 𝓝 θs, ‖θ‖ ^ 2 < 2 * R ^ 2 :=
      (continuous_norm.pow 2).continuousAt.eventually (gt_mem_nhds a2)
    have e3 : ∀ᶠ θ in 𝓝 θs, P / 2 < -inner ℝ (gCE θ) θ :=
      ((hgc.inner continuous_id).neg).continuousAt.eventually
        (lt_mem_nhds (by show P / 2 < P; linarith))
    have e4 : ∀ᶠ θ in 𝓝 θs, S₀ < smoothedMargin θ :=
      (continuousAt_smoothedMargin hθs0).eventually (lt_mem_nhds hSθs)
    have e5 : ∀ᶠ θ in 𝓝 θs, ‖θ‖⁻¹ • θ ∈ Metric.ball φs δ :=
      hnormz.eventually (Metric.isOpen_ball.mem_nhds a5)
    exact e1.and (e2.and (e3.and (e4.and e5)))
  obtain ⟨δ', hδ', hU⟩ := Metric.eventually_nhds_iff.1 evU
  refine ⟨Metric.ball θs δ', Metric.isOpen_ball, ⟨θs, Metric.mem_ball_self hδ'⟩, lam₀, hlam₀,
    fun lam hlam γ hγ h0 ↦ ?_⟩
  obtain ⟨hU1, hU2, hU3, hU4, hU5⟩ := hU h0
  have hθ0' : γ 0 ≠ 0 := by
    intro h; rw [h, norm_zero] at hU1; linarith
  -- `r'(0) > 0`
  have hrate0 : 0 < radialRate lam (γ 0) := by
    rw [radialRate_eq]
    have : 2 * lam * ‖γ 0‖ ^ 2 < P / 2 := by
      have h1 : 2 * lam * ‖γ 0‖ ^ 2 ≤ 2 * lam * (2 * R ^ 2) :=
        mul_le_mul_of_nonneg_left hU2.le (by linarith [hlam.1])
      have h2 : 2 * lam * (2 * R ^ 2) < 2 * lam₀ * (2 * R ^ 2) := by
        have := hlam.2; have : 0 < R ^ 2 := by positivity
        nlinarith
      have h3 : 2 * lam₀ * (2 * R ^ 2) = P / 2 := by simp only [lam₀]; field_simp; ring
      linarith
    linarith
  -- the safe inequality, for all times
  have hsafe : ∀ t, 0 ≤ t → ‖γ t‖ ^ 3 * g < qmin (γ t) := by
    have phase1' : ∀ T, 0 ≤ T → (∀ t ∈ Ioo 0 T, 0 ≤ radialRate lam (γ t)) →
        ∀ t ∈ Icc 0 T, ‖γ t‖ ^ 3 * g < qmin (γ t) ∧ ‖γ 0‖ ≤ ‖γ t‖ ∧
          S₀ ≤ smoothedMargin (γ t) := by
      intro T hT hr t ht
      obtain ⟨h1, h2⟩ := phase1 hγ hθ0' hT hr t ht
      have hne : γ t ≠ 0 := by
        rw [← norm_pos_iff]; exact (norm_pos_iff.2 hθ0').trans_le h1
      exact ⟨safe_of_smoothedMargin hne hgS (hU4.le.trans h2), h1, hU4.le.trans h2⟩
    by_cases hall : ∀ t, 0 < t → 0 ≤ radialRate lam (γ t)
    · intro t ht
      exact (phase1' t ht (fun s hs ↦ hall s hs.1) t ⟨ht, le_rfl⟩).1
    push Not at hall
    obtain ⟨t, ht, hneg⟩ := hall
    -- the first zero `t₁` of `r'`
    set f := fun s ↦ radialRate lam (γ s)
    have hfc : ContinuousOn f (Ici 0) :=
      (continuous_radialRate lam).comp_continuousOn hγ.continuousOn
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
    have ht₁0 : 0 < t₁ := by
      rcases ht₁A.1.1.eq_or_lt with h | h
      · have : f t₁ ≤ 0 := ht₁A.2
        rw [← h] at this
        exact absurd hrate0 (not_lt.2 this)
      · exact h
    have hzero : f t₁ = 0 := by
      refine le_antisymm ht₁A.2 ?_
      by_contra h
      push Not at h
      obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' ht₁0.le (hfc.mono Icc_subset_Ici_self)
        ⟨h.le, hrate0.le⟩
      rcases hs.2.eq_or_lt with h' | h'
      · rw [h'] at hfs; linarith
      · linarith [hpos s ⟨hs.1, h'⟩]
    have hP1 := phase1' t₁ ht₁0.le (fun s hs ↦ (hpos s ⟨hs.1.le, hs.2⟩).le)
    obtain ⟨-, hn₁, hS₁⟩ := hP1 t₁ ⟨ht₁0.le, le_rfl⟩
    have hr₁ : Rs ≤ ‖γ t₁‖ := hU1.le.trans hn₁
    have hne₁ : γ t₁ ≠ 0 := by
      rw [← norm_pos_iff]; exact (norm_pos_iff.2 hθ0').trans_le hn₁
    obtain ⟨hx4, hRr⟩ := hRs ‖γ t₁‖ hr₁
    have hP2 := phase2 hlam.1 hγ ht₁0.le hS₀ hne₁ hzero hS₁ hx4 (g := g) (by
      intro lam' c hlam' h1 h2 ρ hρ
      have := hRr lam' c hlam' (by linarith) h2 ρ hρ
      exact this)
    intro s hs
    rcases le_total s t₁ with h | h
    · exact (hP1 s ⟨hs, h⟩).1
    · exact hP2 s h
  -- consequences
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

/-- **Theorem T for training selections.** Under (W_ε) there are a nonempty open `U` and `λ₀ > 0`
such that for every `λ ∈ (0, λ₀)`, every measurable selection `Φ` of Clarke trajectories of `L_λ`,
every `θ₀ ∈ U` and every `t ≥ 0`, the class `T` is not in the key set `K_ε(Φ t θ₀)`. -/
theorem capture_selection {T : Set (G → ℂ)} {ε : ℝ} (hB : MarginBarrier G m T ε) :
    ∃ U : Set (Param G m), IsOpen U ∧ U.Nonempty ∧ ∃ lam₀ > 0, ∀ lam ∈ Ioo 0 lam₀,
      ∀ Φ, TrainingSelection G .quad m lam Φ → ∀ θ₀ ∈ U, ∀ t, 0 ≤ t →
        T ∉ keySet .quad (Φ t θ₀) ε := by
  obtain ⟨U, hU, hUne, lam₀, hlam₀, h⟩ := capture hB
  refine ⟨U, hU, hUne, lam₀, hlam₀, fun lam hlam Φ hΦ θ₀ hθ₀ t ht hT ↦ ?_⟩
  have hflow := hΦ.isGradFlow
  have := (h lam hlam (fun s ↦ Φ s θ₀) (hflow.traj θ₀) (by simpa [hflow.init] using hθ₀) t ht).2.2
  exact absurd hT.2 (not_le.2 this)

end O56

end MAIS05
