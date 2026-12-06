module

public import MAIS05Research.Dynamics

/-!
# Milestone 10: measurable selections exist for `σ = x²`, `λ > 0`

`exists_isGradTraj`: from every initial point there is a global gradient-flow trajectory of
`L_λ`. The vector field `-∇L_λ` is only locally Lipschitz, so we solve, by Picard–Lindelöf on
`[0, n]`, the globally Lipschitz and bounded *cut-off* field `-φ ∇L_λ`, where `φ` is a Lipschitz
bump equal to `1` on the ball of radius `R = L_λ(θ₀)/λ + 1`. `L_λ` is a Lyapunov function of the
cut-off field (`d/dt L_λ = -φ ‖∇L_λ‖² ≤ 0`), so by coercivity the solution never leaves that ball
and solves the true equation; solutions on `[0, n]` and `[0, N]` agree (Grönwall), and gluing
them gives a solution on `[0, ∞)`.

`selectionsExist`: choosing one trajectory per initial point gives a measurable selection
(each time-`t` map is continuous, `IsGradFlow.continuous`), and each trajectory is a Clarke
trajectory (milestone 1).
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set

namespace MAIS05

variable {G : Type} [Group G] [Fintype G] {m : ℕ} {lam : ℝ}

omit [Group G] in
/-- A Lipschitz bump: `1` on `closedBall 0 R`, `0` outside `closedBall 0 (R + 1)`. -/
def cutoff (R : ℝ) (x : Param G m) : ℝ := max 0 (min 1 (R + 1 - ‖x‖))

omit [Group G] in
lemma cutoff_nonneg (R : ℝ) (x : Param G m) : 0 ≤ cutoff R x := le_max_left _ _

omit [Group G] in
lemma cutoff_le_one (R : ℝ) (x : Param G m) : cutoff R x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

omit [Group G] in
lemma cutoff_eq_one {R : ℝ} {x : Param G m} (h : ‖x‖ ≤ R) : cutoff R x = 1 := by
  simp only [cutoff]
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

omit [Group G] in
lemma cutoff_eq_zero {R : ℝ} {x : Param G m} (h : R + 1 ≤ ‖x‖) : cutoff R x = 0 := by
  simp only [cutoff]
  exact max_eq_left (min_le_of_right_le (by linarith))

omit [Group G] in
lemma abs_cutoff_sub_le (R : ℝ) (x y : Param G m) : |cutoff R x - cutoff R y| ≤ ‖x - y‖ := by
  simp only [cutoff]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
  have := abs_norm_sub_norm_le x y
  rw [show R + 1 - ‖x‖ - (R + 1 - ‖y‖) = -(‖x‖ - ‖y‖) by ring, abs_neg]
  exact this

variable (lam) in
/-- The cut-off gradient field `-φ ∇L_λ`. -/
def cutField (R : ℝ) (x : Param G m) : Param G m :=
  -(cutoff R x • gradient (loss G .quad m lam) x)

lemma cutField_eq {R : ℝ} {x : Param G m} (h : ‖x‖ ≤ R) :
    cutField lam R x = -gradient (loss G .quad m lam) x := by
  simp [cutField, cutoff_eq_one h]

/-- The cut-off field is bounded and globally Lipschitz. -/
lemma cutField_bounds (lam R : ℝ) :
    ∃ Mb K : NNReal, (∀ x : Param G m, ‖cutField lam R x‖ ≤ Mb) ∧
      LipschitzWith K (cutField (G := G) (m := m) lam R) := by
  set g := gradient (loss G .quad m lam)
  obtain ⟨Mb, hMb⟩ := (isCompact_closedBall (0 : Param G m) (R + 1)).exists_bound_of_continuousOn
    (continuous_gradient_loss (G := G) (m := m) lam).continuousOn
  obtain ⟨Kg, hKg⟩ := exists_lipschitz_gradient_loss (G := G) (m := m) lam (R + 1)
  set M := max Mb 0
  have hbound : ∀ x : Param G m, ‖x‖ ≤ R + 1 → ‖g x‖ ≤ M := fun x hx ↦
    (hMb x (by simpa using hx)).trans (le_max_left _ _)
  have hM0' : 0 ≤ M := le_max_right _ _
  refine ⟨M.toNNReal, (M + Kg).toNNReal, fun x ↦ ?_, ?_⟩
  · simp only [cutField, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (cutoff_nonneg R x), Real.coe_toNNReal _ hM0']
    by_cases hx : ‖x‖ ≤ R + 1
    · calc cutoff R x * ‖g x‖ ≤ 1 * M :=
            mul_le_mul (cutoff_le_one R x) (hbound x hx) (norm_nonneg _) zero_le_one
        _ = M := one_mul _
    · rw [cutoff_eq_zero (le_of_not_ge hx), zero_mul]; exact le_max_right _ _
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, cutField, cutField, neg_sub_neg, norm_sub_rev,
      Real.coe_toNNReal _ (by positivity)]
    have hφ := abs_cutoff_sub_le R x y
    have hM0 : 0 ≤ M := le_max_right _ _
    -- a common estimate: `φx gx - φy gy = (φx - φy) gx + φy (gx - gy)`
    have key : ∀ x y : Param G m, ‖x‖ ≤ R + 1 →
        ‖cutoff R x • g x - cutoff R y • g y‖ ≤
          (M + Kg) * ‖x - y‖ ∨ (‖y‖ ≤ R + 1 → False) := by
      intro x y hx
      by_cases hy : ‖y‖ ≤ R + 1
      · left
        have e : cutoff R x • g x - cutoff R y • g y =
            (cutoff R x - cutoff R y) • g x + cutoff R y • (g x - g y) := by
          rw [sub_smul, smul_sub]; abel
        rw [e]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (cutoff_nonneg R y)]
        have h1 : |cutoff R x - cutoff R y| * ‖g x‖ ≤ ‖x - y‖ * M :=
          mul_le_mul (abs_cutoff_sub_le R x y) (hbound x hx) (norm_nonneg _) (norm_nonneg _)
        have h2 : cutoff R y * ‖g x - g y‖ ≤ 1 * (Kg * ‖x - y‖) := by
          refine mul_le_mul (cutoff_le_one R y) ?_ (norm_nonneg _) zero_le_one
          have := hKg.dist_le_mul x (by simpa using hx) y (by simpa using hy)
          rwa [dist_eq_norm, dist_eq_norm] at this
        nlinarith
      · right; exact fun h ↦ hy h
    by_cases hx : ‖x‖ ≤ R + 1
    · by_cases hy : ‖y‖ ≤ R + 1
      · rcases key x y hx with h | h
        · exact h
        · exact (h hy).elim
      · rw [cutoff_eq_zero (le_of_not_ge hy), zero_smul, sub_zero, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (cutoff_nonneg R x)]
        have : cutoff R x = cutoff R x - cutoff R y := by
          rw [cutoff_eq_zero (le_of_not_ge hy), sub_zero]
        rw [this]
        calc (cutoff R x - cutoff R y) * ‖g x‖ ≤ ‖x - y‖ * M :=
              mul_le_mul ((le_abs_self _).trans hφ) (hbound x hx) (norm_nonneg _) (norm_nonneg _)
          _ ≤ (M + Kg) * ‖x - y‖ := by nlinarith [norm_nonneg (x - y), Kg.2]
    · rw [cutoff_eq_zero (le_of_not_ge hx), zero_smul, zero_sub, norm_neg]
      by_cases hy : ‖y‖ ≤ R + 1
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (cutoff_nonneg R y)]
        have : cutoff R y = |cutoff R x - cutoff R y| := by
          rw [cutoff_eq_zero (le_of_not_ge hx), zero_sub, abs_neg,
            abs_of_nonneg (cutoff_nonneg R y)]
        rw [this]
        calc |cutoff R x - cutoff R y| * ‖g y‖ ≤ ‖x - y‖ * M :=
              mul_le_mul hφ (hbound y hy) (norm_nonneg _) (norm_nonneg _)
          _ ≤ (M + Kg) * ‖x - y‖ := by nlinarith [norm_nonneg (x - y), Kg.2]
      · rw [cutoff_eq_zero (le_of_not_ge hy), zero_smul, norm_zero]
        positivity

/-- Solutions of the cut-off equation on `[0, n]`. -/
lemma exists_cutSolution (lam R : ℝ) (θ₀ : Param G m) (n : ℕ) :
    ∃ α : ℝ → Param G m, α 0 = θ₀ ∧
      ∀ t ∈ Icc (0 : ℝ) n, HasDerivWithinAt α (cutField lam R (α t)) (Icc 0 n) t := by
  obtain ⟨Mb, K, hb, hK⟩ := cutField_bounds (G := G) (m := m) lam R
  have hP : IsPicardLindelof (fun _ ↦ cutField lam R) (tmin := 0) (tmax := n)
      ⟨0, ⟨le_rfl, Nat.cast_nonneg n⟩⟩ θ₀ ((Mb : ℝ) * n).toNNReal 0 Mb K := by
    refine IsPicardLindelof.of_time_independent (fun x _ ↦ hb x) (hK.lipschitzOnWith) ?_
    simp only [Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ Mb * n), NNReal.coe_zero, sub_zero]
    rw [max_eq_left (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)]
  exact hP.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

omit [Group G] in
lemma hasDerivAt_of_Icc {α : ℝ → Param G m} {v : Param G m} {a b t : ℝ}
    (h : HasDerivWithinAt α v (Icc a b) t) (ht : t ∈ Ioo a b) : HasDerivAt α v t :=
  h.hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- **Global existence** of the gradient flow of `L_λ` (`λ > 0`). -/
theorem exists_isGradTraj (hlam : 0 < lam) (θ₀ : Param G m) :
    ∃ γ : ℝ → Param G m, γ 0 = θ₀ ∧ IsGradTraj (loss G .quad m lam) γ := by
  set R := loss G .quad m lam θ₀ / lam + 1
  choose α hα0 hα using exists_cutSolution (G := G) (m := m) lam R θ₀
  obtain ⟨_, K, _, hK⟩ := cutField_bounds (G := G) (m := m) lam R
  have hL1 := contDiff_loss (G := G) (m := m) (n := 1) lam
  -- each `α n` stays in the ball of radius `R`
  have hstay : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) n, ‖α n t‖ ≤ R := by
    intro n
    have hanti : AntitoneOn (fun t ↦ loss G .quad m lam (α n t)) (Icc 0 n) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 (n : ℝ))
        (f' := fun t ↦ fderiv ℝ (loss G .quad m lam) (α n t) (cutField lam R (α n t))) ?_ ?_ ?_
      · exact hL1.continuous.comp_continuousOn fun t ht ↦ (hα n t ht).continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (((hL1.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_of_Icc (hα n t (Ioo_subset_Icc_self ht)) ht)).hasDerivWithinAt
      · intro t _
        rw [fderiv_apply_eq_inner_gradient, cutField, inner_neg_right, inner_smul_right,
          real_inner_self_eq_norm_sq]
        exact neg_nonpos.2 (mul_nonneg (cutoff_nonneg _ _) (sq_nonneg _))
    intro t ht
    have := hanti ⟨le_rfl, Nat.cast_nonneg n⟩ ht ht.1
    simp only [hα0] at this
    exact norm_le_of_loss_le hlam this
  -- uniqueness: `α n = α N` on `[0, n]` for `n ≤ N`
  have huniq : ∀ n N : ℕ, n ≤ N → ∀ t ∈ Icc (0 : ℝ) n, α n t = α N t := by
    intro n N hnN t ht
    have hnN' : (n : ℝ) ≤ N := Nat.cast_le.2 hnN
    have hsub : Icc (0 : ℝ) t ⊆ Icc 0 n := Icc_subset_Icc le_rfl ht.2
    have hsub' : Icc (0 : ℝ) t ⊆ Icc 0 N := hsub.trans (Icc_subset_Icc le_rfl hnN')
    have := (gronwall_const (z := fun s ↦ α n s - α N s)
      (z' := fun s ↦ cutField lam R (α n s) - cutField lam R (α N s)) (K := K) ht.1
      (fun s hs ↦ ((hα n s (hsub hs)).continuousWithinAt.mono hsub).sub
        ((hα N s (hsub' hs)).continuousWithinAt.mono hsub'))
      (fun s hs ↦ (hasDerivAt_of_Icc (hα n s (hsub (Ioo_subset_Icc_self hs)))
          ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩).sub
        (hasDerivAt_of_Icc (hα N s (hsub' (Ioo_subset_Icc_self hs)))
          ⟨hs.1, lt_of_lt_of_le hs.2 (ht.2.trans hnN')⟩))
      (fun s _ ↦ by
        have := hK.dist_le_mul (α n s) (α N s)
        rwa [dist_eq_norm, dist_eq_norm] at this)).1
    simp only [hα0, sub_self, norm_zero, zero_mul] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  set γ : ℝ → Param G m := fun t ↦ α (⌈t⌉₊ + 1) t
  refine ⟨γ, by simp [γ, hα0], fun t ht ↦ ?_⟩
  set N := ⌈t⌉₊ + 1
  have htN : t < N := by
    have := Nat.le_ceil t
    simp only [N, Nat.cast_add, Nat.cast_one]
    linarith
  have hγt : γ t = α N t := rfl
  -- `γ = α N` near `t` within `[0, ∞)`
  have hev : γ =ᶠ[𝓝[Ici 0] t] α N := by
    have : Ici (0 : ℝ) ∩ Iio (N : ℝ) ∈ 𝓝[Ici 0] t :=
      inter_mem_nhdsWithin _ (Iio_mem_nhds htN)
    filter_upwards [this] with s hs
    have hs0 : (0 : ℝ) ≤ s := hs.1
    rcases le_total (⌈s⌉₊ + 1) N with h | h
    · exact huniq _ _ h s ⟨hs0, by
        have := Nat.le_ceil s; push_cast; linarith⟩
    · exact (huniq _ _ h s ⟨hs0, hs.2.le⟩).symm
  have hd : HasDerivWithinAt (α N) (cutField lam R (α N t)) (Ici 0) t := by
    have h1 := hα N t ⟨ht, htN.le⟩
    rw [← Ici_inter_Iic] at h1
    exact (hasDerivWithinAt_inter (Iic_mem_nhds htN)).1 h1
  rw [cutField_eq (hstay N t ⟨ht, htN.le⟩)] at hd
  rw [hγt]
  exact hd.congr_of_eventuallyEq hev hγt

/-- **Milestone 10.** Measurable selections of Clarke trajectories exist for `σ = x²`, `λ > 0`. -/
theorem selectionsExist (hlam : 0 < lam) : SelectionsExist G .quad m lam := by
  choose γ hγ0 hγ using exists_isGradTraj (G := G) (m := m) hlam
  have hΦ : IsGradFlow lam (fun t θ₀ ↦ γ θ₀ t) := ⟨hγ0, hγ⟩
  exact ⟨fun t θ₀ ↦ γ θ₀ t, hγ0, fun θ₀ ↦ (hγ θ₀).isClarkeTrajectory (contDiff_loss (n := 1) lam),
    fun t ht ↦ (hΦ.continuous hlam ht).measurable⟩

end MAIS05
