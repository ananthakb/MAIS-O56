module

public import MAIS05Research.O56Refute.Refute

/-!
# O56 refutation, part 6: the abstract layer of the margin barrier

The proof (`paper/o56.tex`, §6–§8) obtains the margin barrier (W_ε) (Definition 5.5 of the paper) from a
second-order analysis around a compact family `𝓜` of maximizers. This file proves the **abstract,
problem-independent** parts of that argument, so that what remains outside Lean is a single
concrete statement about `S₃`.

* `finsler_uniform` (**Finsler's lemma, uniform version**): if `Q_G ≥ 0` and `Q_H > 0` wherever
  `Q_G = 0` on the unit sphere, uniformly over a compact parameter space, then
  `Q_H + c Q_G ≥ a > 0` on the unit sphere for one `c ≥ 0` and one `a > 0`. This is why only the
  *qualitative* second-order condition along the family is needed (§7.3 of the paper, Lemma 7.3 and
  Corollary 7.5).
* `variance_penalty_bound` (**Lemma 1**, the variance-penalty dual bound, finite form; Lemma 7.1 of the
  paper): if
  `m ≤ q_k ≤ m + C` and `q̄` is the `μ`-weighted mean, then
  `(Σμ) m ≤ Σ μ q − (1/C) Σ μ (q − q̄)²`.
* `marginBarrier_of_strictMaxModulo` (**barrier from a strict local maximum modulo a compact set**;
  Proposition 6.2 of the paper):
  if `γ̄ ≡ γ* > 0` on a compact `𝓜` in the unit sphere, `γ̄ < γ*` on `(V ∩ S) ∖ 𝓜` for an open
  `V ⊇ 𝓜`, and `b_T < ε` on `𝓜` (with nonzero centred logits there), then (W_ε) holds.
* `not_O56At_of_strictMaxModulo`, `not_O56At_of_sgnStrictMaxModulo`: hence, if such an `𝓜` exists at
  width `m` with `b_T ≡ 0` on `𝓜`, then `¬ O56At m τ` for every `τ`.

So the hypothesis of the Lean refutation becomes: *there is a compact set of unit-norm parameters,
on which the sign weight vanishes, that is a strict local maximum of the normalized margin modulo
itself*. In the paper this is Theorem 7.11(a) for the pentagon family (Proposition 4.1, with the second-order
condition (T5) from Theorem 8.7 and Corollary 8.8), followed by padding (Proposition 6.4).
-/

@[expose] public noncomputable section

open Filter Topology Set Metric

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

/-! ## 1. Finsler's lemma, uniform over a compact parameter space -/

/-- **Finsler's lemma, uniform version.** -/
theorem finsler_uniform {P E : Type*} [TopologicalSpace P] [CompactSpace P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (QH QG : P → E → ℝ)
    (hH : Continuous fun z : P × E ↦ QH z.1 z.2) (hG : Continuous fun z : P × E ↦ QG z.1 z.2)
    (hGnn : ∀ p x, 0 ≤ QG p x)
    (hpos : ∀ p x, ‖x‖ = 1 → QG p x = 0 → 0 < QH p x) :
    ∃ c a : ℝ, 0 ≤ c ∧ 0 < a ∧ ∀ p x, ‖x‖ = 1 → a ≤ QH p x + c * QG p x := by
  set Z : Set (P × E) := univ ×ˢ sphere (0 : E) 1 with hZdef
  have hZ : IsCompact Z := isCompact_univ.prod (isCompact_sphere 0 1)
  set O : ℕ → Set (P × E) := fun n ↦ {z | 0 < QH z.1 z.2 + n * QG z.1 z.2} with hOdef
  have hO : ∀ n, IsOpen (O n) := fun n ↦
    isOpen_lt continuous_const (hH.add (continuous_const.mul hG))
  have hcov : Z ⊆ ⋃ n, O n := by
    rintro ⟨p, x⟩ ⟨-, hx⟩
    have hx1 : ‖x‖ = 1 := by simpa using hx
    rcases (hGnn p x).eq_or_lt with h | h
    · refine mem_iUnion.2 ⟨0, ?_⟩
      simp [O, hpos p x hx1 h.symm]
    · obtain ⟨n, hn⟩ := exists_nat_gt (-QH p x / QG p x)
      refine mem_iUnion.2 ⟨n, ?_⟩
      have h1 : -QH p x < n * QG p x := (div_lt_iff₀ h).1 hn
      show 0 < QH p x + n * QG p x
      linarith
  have hmono : Monotone O := by
    intro i j hij z hz
    change 0 < QH z.1 z.2 + i * QG z.1 z.2 at hz
    change 0 < QH z.1 z.2 + j * QG z.1 z.2
    have : (i : ℝ) * QG z.1 z.2 ≤ j * QG z.1 z.2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (hGnn _ _)
    linarith
  obtain ⟨n, hn⟩ := hZ.elim_directed_cover O hO hcov hmono.directed_le
  rcases Z.eq_empty_or_nonempty with hZe | hZne
  · refine ⟨n, 1, by positivity, one_pos, fun p x hx ↦ ?_⟩
    have : (p, x) ∈ Z := ⟨mem_univ _, by simpa using hx⟩
    rw [hZe] at this
    exact this.elim
  · have hf : ContinuousOn (fun z : P × E ↦ QH z.1 z.2 + n * QG z.1 z.2) Z :=
      (hH.add (continuous_const.mul hG)).continuousOn
    obtain ⟨z₀, hz₀, hmin⟩ := hZ.exists_isMinOn hZne hf
    refine ⟨n, QH z₀.1 z₀.2 + n * QG z₀.1 z₀.2, by positivity, hn hz₀, fun p x hx ↦ ?_⟩
    exact hmin (show (p, x) ∈ Z from ⟨mem_univ _, by simpa using hx⟩)

/-! ## 2. Lemma 1: the variance-penalty dual bound -/

/-- **Lemma 1** (finite form). If `m ≤ q_k ≤ m + C` (`C > 0`) for every `k ∈ s`, the weights are
nonnegative and `q̄` is the weighted mean (`(Σμ) q̄ = Σ μ q`), then
`(Σμ) m ≤ Σ μ q − (1/C) Σ μ (q − q̄)²`. -/
theorem variance_penalty_bound {ι : Type*} (s : Finset ι) (μ q : ι → ℝ) {mq C qbar : ℝ}
    (hC : 0 < C) (hμ : ∀ k ∈ s, 0 ≤ μ k) (hq : ∀ k ∈ s, mq ≤ q k ∧ q k ≤ mq + C)
    (hbar : (∑ k ∈ s, μ k) * qbar = ∑ k ∈ s, μ k * q k) :
    (∑ k ∈ s, μ k) * mq ≤ ∑ k ∈ s, μ k * q k - (1 / C) * ∑ k ∈ s, μ k * (q k - qbar) ^ 2 := by
  -- (a) termwise `μ (q - m)² ≤ C μ (q - m)`
  have ha : ∑ k ∈ s, μ k * (q k - mq) ^ 2 ≤ C * ∑ k ∈ s, μ k * (q k - mq) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    obtain ⟨h1, h2⟩ := hq k hk
    have hd : 0 ≤ q k - mq := by linarith
    have : (q k - mq) ^ 2 ≤ C * (q k - mq) := by nlinarith
    nlinarith [hμ k hk]
  -- (b) the weighted variance is at most the second moment about `m`
  have hb : ∑ k ∈ s, μ k * (q k - qbar) ^ 2 ≤ ∑ k ∈ s, μ k * (q k - mq) ^ 2 := by
    have hsplit : ∑ k ∈ s, μ k * (q k - mq) ^ 2 = ∑ k ∈ s, μ k * (q k - qbar) ^ 2
        + 2 * (qbar - mq) * (∑ k ∈ s, μ k * q k - (∑ k ∈ s, μ k) * qbar)
        + (∑ k ∈ s, μ k) * (qbar - mq) ^ 2 := by
      have : ∀ k, μ k * (q k - mq) ^ 2 = μ k * (q k - qbar) ^ 2
          + 2 * (qbar - mq) * (μ k * q k) - 2 * (qbar - mq) * qbar * μ k
          + (qbar - mq) ^ 2 * μ k := fun k ↦ by ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    have hS : 0 ≤ ∑ k ∈ s, μ k := Finset.sum_nonneg hμ
    rw [hsplit, hbar, sub_self, mul_zero, add_zero]
    nlinarith [sq_nonneg (qbar - mq)]
  -- (c) combine
  have hsum : ∑ k ∈ s, μ k * (q k - mq) = ∑ k ∈ s, μ k * q k - (∑ k ∈ s, μ k) * mq := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hvar : (1 / C) * ∑ k ∈ s, μ k * (q k - qbar) ^ 2 ≤ ∑ k ∈ s, μ k * (q k - mq) := by
    rw [one_div, inv_mul_le_iff₀ hC]
    exact hb.trans ha
  linarith

/-! ## 3. The margin barrier from a strict local maximum modulo a compact set -/

variable {G : Type} [Group G] [Fintype G] [Nontrivial G] {m : ℕ}

lemma conjClass_finite (χ : G → ℂ) : (conjClass χ).Finite :=
  (Set.finite_singleton _).insert _

lemma finite_of_mem_RG {T : Set (G → ℂ)} (hT : T ∈ RG G) : T.Finite := by
  obtain ⟨χ, -, rfl⟩ := hT
  exact conjClass_finite χ

/-- **The margin barrier (W_ε) from a strict local maximum of `γ̄` modulo a compact set.** -/
theorem marginBarrier_of_strictMaxModulo {T : Set (G → ℂ)} (hTf : T.Finite) {ε : ℝ}
    {M : Set (Param G m)} (hMc : IsCompact M) (hMne : M.Nonempty) (hMs : M ⊆ sphere 0 1)
    {γs : ℝ} (hγs : 0 < γs) (hγM : ∀ φ ∈ M, gammaBar φ = γs)
    {V : Set (Param G m)} (hVo : IsOpen V) (hMV : M ⊆ V)
    (hmax : ∀ φ ∈ V ∩ sphere 0 1, φ ∉ M → gammaBar φ < γs)
    (hcl : ∀ φ ∈ M, centeredLogit .quad φ ≠ 0) (hTε : ∀ φ ∈ M, classWeight .quad φ T < ε) :
    MarginBarrier G m T ε := by
  -- an open set around `M` on which `b_T < ε`
  set W : Set (Param G m) := V ∩ interior {ψ | classWeight .quad ψ T < ε} with hWdef
  have hWo : IsOpen W := hVo.inter isOpen_interior
  have hMW : M ⊆ W := fun φ hφ ↦ ⟨hMV hφ, mem_interior_iff_mem_nhds.2
    ((continuousAt_classWeight (hcl φ hφ) hTf).eventually (gt_mem_nhds (hTε φ hφ)))⟩
  obtain ⟨δ, hδ, hδW⟩ := hMc.exists_cthickening_subset_open hWo hMW
  set N : Set (Param G m) := cthickening δ M ∩ sphere 0 1 with hNdef
  have hNW : N ⊆ W := fun φ hφ ↦ hδW hφ.1
  obtain ⟨φs, hφs⟩ := hMne
  -- the relative boundary
  set B : Set (Param G m) := N ∩ closure (sphere 0 1 \ N) with hBdef
  have hBM : ∀ φ ∈ B, φ ∉ M := by
    rintro φ ⟨-, hcl'⟩ hφM
    obtain ⟨b, ⟨hbS, hbN⟩, hb⟩ := Metric.mem_closure_iff.1 hcl' δ hδ
    exact hbN ⟨thickening_subset_cthickening _ _
      (ball_subset_thickening hφM δ (by rwa [mem_ball, dist_comm])), hbS⟩
  have hBc : IsCompact B :=
    (hMc.cthickening.inter_right isClosed_sphere).inter_right isClosed_closure
  have hBlt : ∀ φ ∈ B, gammaBar φ < γs := fun φ hφ ↦
    hmax φ ⟨(hNW hφ.1).1, hφ.1.2⟩ (hBM φ hφ)
  have hγeq : ∀ φ ∈ B, gammaBar φ = qmin φ := fun φ hφ ↦
    gammaBar_of_norm_eq_one (by simpa using hφ.1.2)
  -- the boundary value
  obtain ⟨γb, hγb, hγbB⟩ : ∃ γb : ℝ, γb < γs ∧ ∀ φ ∈ B, gammaBar φ ≤ γb := by
    rcases B.eq_empty_or_nonempty with hBe | hBne
    · exact ⟨0, hγs, by simp [hBe]⟩
    · obtain ⟨φ₀, hφ₀, hmaxB⟩ := hBc.exists_isMaxOn hBne continuous_qmin.continuousOn
      refine ⟨gammaBar φ₀, hBlt φ₀ hφ₀, fun φ hφ ↦ ?_⟩
      rw [hγeq φ hφ, hγeq φ₀ hφ₀]
      exact hmaxB hφ
  refine ⟨N, φs, γb, isClosed_cthickening.inter isClosed_sphere, hMs hφs, ⟨δ, hδ, ?_⟩, ?_,
    hγbB, fun φ hφ _ ↦ ?_⟩
  · rintro ψ ⟨hψS, hψb⟩
    exact ⟨thickening_subset_cthickening _ _ (ball_subset_thickening hφs δ hψb), hψS⟩
  · rw [hγM φs hφs]
    exact max_lt hγb hγs
  · exact interior_subset (hNW hφ).2

/-- **`¬ O56At` from a strict local maximum modulo a compact set with vanishing class weight.**
If at width `m` there is a nonempty compact set `M` of unit-norm parameters with `γ̄ ≡ γ* > 0` on
`M`, `γ̄ < γ*` on `(V ∩ S) ∖ M` for some open `V ⊇ M`, nonzero centred logits and `b_T = 0` on `M`,
then O56 fails at `(m, τ)` for every `τ`. -/
theorem not_O56At_of_strictMaxModulo {m : ℕ} {T : Set (S3 → ℂ)} (hT : T ∈ RG S3)
    {M : Set (Param S3 m)} (hMc : IsCompact M) (hMne : M.Nonempty) (hMs : M ⊆ sphere 0 1)
    {γs : ℝ} (hγs : 0 < γs) (hγM : ∀ φ ∈ M, gammaBar φ = γs)
    {V : Set (Param S3 m)} (hVo : IsOpen V) (hMV : M ⊆ V)
    (hmax : ∀ φ ∈ V ∩ sphere 0 1, φ ∉ M → gammaBar φ < γs)
    (hcl : ∀ φ ∈ M, centeredLogit .quad φ ≠ 0) (hT0 : ∀ φ ∈ M, classWeight .quad φ T = 0)
    (τ : ℝ) : ¬ O56At m τ :=
  not_O56At_of_barrier hT one_pos (fun ε hε ↦ marginBarrier_of_strictMaxModulo
    (finite_of_mem_RG hT) hMc hMne hMs hγs hγM hVo hMV hmax hcl
    (fun φ hφ ↦ by rw [hT0 φ hφ]; exact hε.1)) τ

/-- The same for the sign class of `S₃` (the form used by the paper). -/
theorem not_O56At_of_sgnStrictMaxModulo {m : ℕ}
    {M : Set (Param S3 m)} (hMc : IsCompact M) (hMne : M.Nonempty) (hMs : M ⊆ sphere 0 1)
    {γs : ℝ} (hγs : 0 < γs) (hγM : ∀ φ ∈ M, gammaBar φ = γs)
    {V : Set (Param S3 m)} (hVo : IsOpen V) (hMV : M ⊆ V)
    (hmax : ∀ φ ∈ V ∩ sphere 0 1, φ ∉ M → gammaBar φ < γs)
    (hcl : ∀ φ ∈ M, centeredLogit .quad φ ≠ 0) (hT0 : ∀ φ ∈ M, classWeight .quad φ sgnClass = 0)
    (τ : ℝ) : ¬ O56At m τ :=
  not_O56At_of_strictMaxModulo sgnClass_mem_RG hMc hMne hMs hγs hγM hVo hMV hmax hcl hT0 τ

/-! ## 4. The interface predicate -/

variable (G) in
/-- **Strict local maximum of `γ̄` modulo a compact set** `M` of unit-norm parameters, with value
`γs > 0`: the common interface between the analytic layer (Morse–Bott, padding) and the barrier. -/
def StrictMaxModulo (m : ℕ) (M : Set (Param G m)) (γs : ℝ) : Prop :=
  IsCompact M ∧ M.Nonempty ∧ M ⊆ sphere 0 1 ∧ 0 < γs ∧ (∀ φ ∈ M, gammaBar φ = γs) ∧
    ∃ V : Set (Param G m), IsOpen V ∧ M ⊆ V ∧ ∀ φ ∈ V ∩ sphere 0 1, φ ∉ M → gammaBar φ < γs

/-- **`¬ O56At` from `StrictMaxModulo` with vanishing sign weight.** -/
theorem not_O56At_of_StrictMaxModulo {m : ℕ} {M : Set (Param S3 m)} {γs : ℝ}
    (hM : StrictMaxModulo S3 m M γs) (hcl : ∀ φ ∈ M, centeredLogit .quad φ ≠ 0)
    (hT0 : ∀ φ ∈ M, classWeight .quad φ sgnClass = 0) (τ : ℝ) : ¬ O56At m τ := by
  obtain ⟨hMc, hMne, hMs, hγs, hγM, V, hVo, hMV, hmax⟩ := hM
  exact not_O56At_of_sgnStrictMaxModulo hMc hMne hMs hγs hγM hVo hMV hmax hcl hT0 τ

end O56

end MAIS05
