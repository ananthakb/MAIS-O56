module

public import MAIS05Research.O56Refute.Final

/-!
# O56 refutation, part 11: the bridge to the certified statement, and fixed thresholds

The numerical certificates (Theorem U with Prop. R: Theorem 8.7 with Proposition 8.1 of `paper/o56.tex`)
certify the second-order condition **on the normal space** `N_p = span(Φ p, DΦ(p))^⟂`:
`hᵀ K_C(p) h ≥ m₀ ‖h‖²` for `h ∈ N_p`. This file proves,
in Lean, that this implies the form used by `TrapFamily.sosc` (positivity up to the radial direction
on `range DΦ(p)^⟂`), with `B = (m₀ + 2)/R²` (Corollary 8.8 of the paper). The proof uses three facts:

* **Euler identities for the cubic margins.** `D₁(θ, θ) = 3 q(θ)` and
  `D₂(θ, h + tθ) = D₂(θ, h) + 2t D₁(θ, h) + 3t² q(θ)` (`marginD1_self`, `marginD2_add_smul_self`).
* **Radial behaviour of the second variation.** Consequently, at a KKT point with active margins `1`,
  `Q(n + tθ) = Q(n) − 4t⟪θ, n⟫ − 2t²‖θ‖²` (`Qform_add_smul_self`, i.e. `K_C θ = −2θ`).
* **The family is tangent to the sphere.** A family of constant norm has `Φ p ⟂ range DΦ(p)`
  (`inner_fderiv_eq_zero_of_norm_const`).

So the only unformalized input of `not_O56_of_S3SOSCN` is *exactly* the certified statement
`λ_min(K_C(p)|N_p) ≥ m₀ > 0` for all `p`.

It also proves the **fixed-threshold** form (`not_tendsto_liminf_of_S3SOSCN`): for every `ε > 0`,
every `τ ≠ 0` and every width `m ≥ 10`, `lim_{λ→0⁺} liminf_t μ_t^λ({𝓡(S₃)}) = 1` fails.
-/

@[expose] public noncomputable section

open Finset Metric Set Filter Topology

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

variable {G : Type} [Group G] [Fintype G] {m : ℕ}

/-! ## 1. Euler identities for the expansion terms -/

lemma logitD1_add_smul_self (θ h : Param G m) (t : ℝ) (a b c : G) :
    logitD1 θ (h + t • θ) a b c = logitD1 θ h a b c + 3 * t * logit .quad θ a b c := by
  simp only [logitD1, logit, Activation.fn_quad, u_add, v_add, w_add, u_smul, v_smul, w_smul,
    mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  ring

lemma logitD2_add_smul_self (θ h : Param G m) (t : ℝ) (a b c : G) :
    logitD2 θ (h + t • θ) a b c
      = logitD2 θ h a b c + 2 * t * logitD1 θ h a b c + 3 * t ^ 2 * logit .quad θ a b c := by
  simp only [logitD2, logitD1, logit, Activation.fn_quad, u_add, v_add, w_add, u_smul, v_smul,
    w_smul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  ring

lemma marginD1_add_smul_self (θ h : Param G m) (t : ℝ) (p : G × G) (c : G) :
    marginD1 θ (h + t • θ) p c = marginD1 θ h p c + 3 * t * margin θ p c := by
  simp only [marginD1, margin, logitVec, logitD1_add_smul_self]; ring

lemma marginD2_add_smul_self (θ h : Param G m) (t : ℝ) (p : G × G) (c : G) :
    marginD2 θ (h + t • θ) p c
      = marginD2 θ h p c + 2 * t * marginD1 θ h p c + 3 * t ^ 2 * margin θ p c := by
  simp only [marginD2, marginD1, margin, logitVec, logitD2_add_smul_self]; ring

/-! ## 2. The second variation in the radial direction (`K_C θ = −2θ`) -/

theorem Qform_add_smul_self {μ₀ C : ℝ} {A : Finset ((G × G) × G)} (hA : A.Nonempty)
    {θ : Param G m} (h1 : ∀ x ∈ A, margin θ x.1 x.2 = 1)
    (hkkt : ∀ h, μ₀ * ∑ x ∈ A, marginD1 θ h x.1 x.2 = 2 * inner ℝ θ h) (n : Param G m) (t : ℝ) :
    Qform μ₀ C A θ (n + t • θ) = Qform μ₀ C A θ n - 4 * t * inner ℝ θ n - 2 * t ^ 2 * ‖θ‖ ^ 2 := by
  have hcard : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  -- the KKT identity at `h = θ`: `3 μ₀ |A| = 2 ‖θ‖²`
  have hR : 3 * μ₀ * A.card = 2 * ‖θ‖ ^ 2 := by
    have := hkkt θ
    have e : ∑ x ∈ A, marginD1 θ θ x.1 x.2 = 3 * A.card := by
      have : ∀ x ∈ A, marginD1 θ θ x.1 x.2 = 3 := fun x hx ↦ by
        have := marginD1_add_smul_self θ 0 1 x.1 x.2
        rw [zero_add, one_smul] at this
        rw [this, h1 x hx]
        simp [marginD1, logitD1, u, v, w]
      rw [sum_congr rfl this, sum_const, nsmul_eq_mul]; ring
    rw [e, real_inner_self_eq_norm_sq] at this
    linarith
  have hk := hkkt n
  -- the pieces
  have hnorm : ‖n + t • θ‖ ^ 2 = ‖n‖ ^ 2 + 2 * t * inner ℝ θ n + t ^ 2 * ‖θ‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_comm]
    ring
  have hD2 : ∑ x ∈ A, marginD2 θ (n + t • θ) x.1 x.2
      = ∑ x ∈ A, marginD2 θ n x.1 x.2 + 2 * t * ∑ x ∈ A, marginD1 θ n x.1 x.2
        + 3 * t ^ 2 * A.card := by
    rw [sum_congr rfl fun x hx ↦ by rw [marginD2_add_smul_self, h1 x hx], sum_add_distrib,
      sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    ring
  have hD1 : ∀ x ∈ A, marginD1 θ (n + t • θ) x.1 x.2 = marginD1 θ n x.1 x.2 + 3 * t := fun x hx ↦ by
    rw [marginD1_add_smul_self, h1 x hx, mul_one]
  have hmean : (∑ y ∈ A, marginD1 θ (n + t • θ) y.1 y.2) / A.card
      = (∑ y ∈ A, marginD1 θ n y.1 y.2) / A.card + 3 * t := by
    rw [sum_congr rfl hD1, sum_add_distrib, sum_const, nsmul_eq_mul]
    field_simp
  have hvar : ∑ x ∈ A, (marginD1 θ (n + t • θ) x.1 x.2
        - (∑ y ∈ A, marginD1 θ (n + t • θ) y.1 y.2) / A.card) ^ 2
      = ∑ x ∈ A, (marginD1 θ n x.1 x.2 - (∑ y ∈ A, marginD1 θ n y.1 y.2) / A.card) ^ 2 := by
    rw [hmean]
    refine sum_congr rfl fun x hx ↦ ?_
    rw [hD1 x hx]; ring
  unfold Qform
  rw [hnorm, hD2, hvar]
  linear_combination (-4 * t) * hk - (2 * t ^ 2) * hR

/-! ## 3. A constant-norm family is tangent to the sphere -/

theorem inner_fderiv_eq_zero_of_norm_const {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {Φ : F → E} {T : F →L[ℝ] E}
    {p : F} (hΦ : HasFDerivAt Φ T p) {R : ℝ} (hn : ∀ q, ‖Φ q‖ = R) (v : F) :
    inner ℝ (Φ p) (T v) = 0 := by
  have h1 : HasFDerivAt (fun q ↦ ‖Φ q‖ ^ 2) (2 • (innerSL ℝ (Φ p)).comp T) p := hΦ.norm_sq
  have h2 : HasFDerivAt (fun q ↦ ‖Φ q‖ ^ 2) (0 : F →L[ℝ] ℝ) p := by
    have : (fun q ↦ ‖Φ q‖ ^ 2) = fun _ ↦ R ^ 2 := funext fun q ↦ by rw [hn q]
    rw [this]; exact hasFDerivAt_const _ _
  have := congrArg (fun L : F →L[ℝ] ℝ ↦ L v) (h1.unique h2)
  simp at this
  exact this

/-! ## 4. The bridge: positivity on the normal space implies the `TrapFamily` form -/

theorem sosc_of_normal {k : ℕ} (Φ : EuclideanSpace ℝ (Fin k) → Param G m)
    (T : EuclideanSpace ℝ (Fin k) → (EuclideanSpace ℝ (Fin k) →L[ℝ] Param G m))
    (hΦ : ∀ p, HasFDerivAt Φ (T p) p) {R : ℝ} (hR : 0 < R) (hn : ∀ p, ‖Φ p‖ = R)
    {A : Finset ((G × G) × G)} (hA : A.Nonempty) {μ₀ C : ℝ}
    (h1 : ∀ p, ∀ x ∈ A, margin (Φ p) x.1 x.2 = 1)
    (hkkt : ∀ p h, μ₀ * ∑ x ∈ A, marginD1 (Φ p) h x.1 x.2 = 2 * inner ℝ (Φ p) h) {m₀ : ℝ}
    (hm₀ : 0 < m₀)
    (hN : ∀ p n, inner ℝ (Φ p) n = 0 → (∀ v, inner ℝ n (T p v) = 0) →
      m₀ * ‖n‖ ^ 2 ≤ Qform μ₀ C A (Φ p) n) :
    ∀ p h, (∀ v, inner ℝ h (T p v) = 0) →
      m₀ * ‖h‖ ^ 2 ≤ Qform μ₀ C A (Φ p) h + (m₀ + 2) / R ^ 2 * inner ℝ (Φ p) h ^ 2 := by
  intro p h hh
  have hR2 : 0 < R ^ 2 := by positivity
  have hθ2 : ‖Φ p‖ ^ 2 = R ^ 2 := by rw [hn p]
  set t : ℝ := inner ℝ (Φ p) h / R ^ 2 with ht
  set n : Param G m := h - t • Φ p with hndef
  have hhn : h = n + t • Φ p := by rw [hndef]; abel
  have hθn : inner ℝ (Φ p) n = 0 := by
    rw [hndef, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hθ2, ht]
    field_simp; ring
  have hnT : ∀ v, inner ℝ n (T p v) = 0 := fun v ↦ by
    rw [hndef, inner_sub_left, inner_smul_left, hh v,
      inner_fderiv_eq_zero_of_norm_const (hΦ p) hn v]
    simp
  have hQ := Qform_add_smul_self (C := C) hA (h1 p) (hkkt p) n t
  rw [← hhn, hθn, hθ2] at hQ
  have hNn := hN p n hθn hnT
  have hnorm : ‖h‖ ^ 2 = ‖n‖ ^ 2 + t ^ 2 * R ^ 2 := by
    rw [hhn, norm_add_sq_real, inner_smul_right, real_inner_comm, hθn, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, hθ2]
    ring
  have hin : inner ℝ (Φ p) h = t * R ^ 2 := by rw [ht]; field_simp
  rw [hin, hnorm]
  have : (m₀ + 2) / R ^ 2 * (t * R ^ 2) ^ 2 = (m₀ + 2) * t ^ 2 * R ^ 2 := by
    field_simp
  rw [this]
  nlinarith [sq_nonneg t]

/-! ## 5. The final theorems in terms of the certified statement -/

/-- **The certified bound with an explicit constant**: `λ_min(K_C(p)|N_p) ≥ m₀` on the normal space
`N_p = span(Φ p, DΦ(p))^⟂` of the S₃ trap family, for every `p` (Theorem 8.7 of the paper, for a
fixed `m₀`). Theorem U (with Prop. R) gives it at `C = μ₀ ≈ 0.19` with `m₀ = ε₀ − η − δ`
(`S3SOSCNBound_of_SOSCert`), hence with `m₀ = 0.2304` (`uniform_bound_of_SOSCert`). -/
def S3SOSCNBound (C m₀ : ℝ) : Prop :=
  ∀ p n, inner ℝ (fam p) n = 0 → (∀ v, inner ℝ n (famD p v) = 0) →
    m₀ * ‖n‖ ^ 2 ≤ Qform (1 / (9 * κ)) C Afam (fam p) n

/-- **The certified statement**: `λ_min(K_C(p)|N_p) ≥ m₀ > 0` on the normal space
`N_p = span(Φ p, DΦ(p))^⟂` of the S₃ trap family, for every `p` and some `m₀ > 0`
(`S3SOSCNBound C m₀`). This is what Theorem U (with Prop. R) certifies, at `C = μ₀ ≈ 0.19` with
`m₀ ≥ 0.2304999999948583`; the explicit constant is kept by `S3SOSCNBound`. -/
def S3SOSCN (C : ℝ) : Prop :=
  ∃ m₀ : ℝ, 0 < m₀ ∧ S3SOSCNBound C m₀

/-- A smaller constant is still a bound. -/
theorem S3SOSCNBound_mono {C m m' : ℝ} (hm : m ≤ m') (h : S3SOSCNBound C m') :
    S3SOSCNBound C m := fun p n hn hT ↦
  (mul_le_mul_of_nonneg_right hm (sq_nonneg ‖n‖)).trans (h p n hn hT)

/-- **Corollary 8.8 (Bridge), with explicit constants**: the bound `m₀` on the normal spaces gives
the trap-family form on `range DΦ(p)^⟂` with the same `m₀` and `B = (m₀ + 2)/R²`, where
`R = √90 κ = ‖Φ(p)‖` for every `p` (`norm_fam_eq`). -/
theorem S3SOSCBound_of_S3SOSCNBound {C m₀ : ℝ} (hm₀ : 0 < m₀) (h : S3SOSCNBound C m₀) :
    S3SOSCBound C m₀ ((m₀ + 2) / (√90 * κ) ^ 2) := by
  have hR : 0 < √90 * κ := mul_pos (Real.sqrt_pos.2 (by norm_num)) κ_pos
  exact sosc_of_normal fam famD hasFDerivAt_famD hR norm_fam_eq Afam_nonempty
    (fun p x hx ↦ margin_fam_of_mem_Afam p hx) kkt_fam hm₀ h

/-- The same, with `R = ‖Φ(p)‖` written as in the paper (`‖Φ(p)‖` does not depend on `p`). -/
theorem S3SOSCBound_of_S3SOSCNBound' {C m₀ : ℝ} (hm₀ : 0 < m₀) (h : S3SOSCNBound C m₀)
    (p₀ : EuclideanSpace ℝ (Fin 7)) :
    S3SOSCBound C m₀ ((m₀ + 2) / ‖fam p₀‖ ^ 2) := by
  rw [norm_fam_eq]
  exact S3SOSCBound_of_S3SOSCNBound hm₀ h

theorem S3SOSC_of_S3SOSCN {C : ℝ} (h : S3SOSCN C) : S3SOSC C := by
  obtain ⟨m₀, hm₀, hN⟩ := h
  exact ⟨m₀, (m₀ + 2) / (√90 * κ) ^ 2, hm₀, S3SOSCBound_of_S3SOSCNBound hm₀ hN⟩

/-- **Main theorem.** The certified second-order condition on the normal spaces of the S₃ trap
family (for some `C ∈ (0, 1/2]`) refutes `O56At m τ` for every width `m ≥ 10` and every `τ`. -/
theorem not_O56At_of_S3SOSCN {C : ℝ} (hC : 0 < C) (hC2 : C ≤ 1 / 2) (hs : S3SOSCN C) {m : ℕ}
    (hm : 10 ≤ m) (τ : ℝ) : ¬ O56At m τ :=
  not_O56At_of_S3SOSC hC hC2 (S3SOSC_of_S3SOSCN hs) hm τ

/-- **Conjecture 5.6 (O56) is false**, given the certified statement `S3SOSCN C`. -/
theorem not_O56_of_S3SOSCN {C : ℝ} (hC : 0 < C) (hC2 : C ≤ 1 / 2) (hs : S3SOSCN C) : ¬ O56 :=
  not_O56_of_S3SOSC hC hC2 (S3SOSC_of_S3SOSCN hs)

/-- **Fixed thresholds.** Under the same hypothesis, for every threshold `ε > 0`, every `τ ≠ 0`,
every width `m ≥ 10` and every family of training selections, the limit
`lim_{λ→0⁺} liminf_t μ_t^λ({𝓡(S₃)}) = 1` fails. -/
theorem not_tendsto_liminf_of_S3SOSCN {C : ℝ} (hC : 0 < C) (hC2 : C ≤ 1 / 2) (hs : S3SOSCN C)
    {m : ℕ} (hm : 10 ≤ m) {ε τ : ℝ} (hε : 0 < ε) (hτ : τ ≠ 0)
    (Φs : ℝ → ℝ → Param S3 m → Param S3 m)
    (hΦs : ∀ lam > 0, TrainingSelection S3 .quad m lam (Φs lam)) :
    ¬ Tendsto (fun lam ↦ liminf (fun t ↦ selectionLaw S3 .quad m τ (Φs lam) ε t (RG S3)) atTop)
      (𝓝[>] 0) (𝓝 1) := by
  set F := s3TrapFamily hC hC2 (S3SOSC_of_S3SOSCN hs)
  obtain ⟨hMc, hMne, hMs, hγs, hγM, V, hVo, hMV, hmax⟩ := F.strictMaxModulo.pad hm
  refine not_tendsto_liminf_of_barrier sgnClass_mem_RG hτ
    (marginBarrier_of_strictMaxModulo (finite_of_mem_RG sgnClass_mem_RG) hMc hMne hMs hγs hγM
      hVo hMV hmax ?_ ?_) Φs hΦs
  · rintro _ ⟨_, ⟨_, ⟨p, rfl⟩, rfl⟩, rfl⟩
    rw [centeredLogit_padParam, centeredLogit_smul]
    intro h0
    apply F.centeredLogit_ne p
    exact (smul_eq_zero.1 h0).resolve_left (pow_ne_zero _ (inv_ne_zero F.R_pos.ne'))
  · rintro _ ⟨_, ⟨_, ⟨p, rfl⟩, rfl⟩, rfl⟩
    rw [classWeight_padParam, classWeight_smul (inv_pos.2 F.R_pos)]
    exact (F.classWeight_eq_zero p).symm ▸ hε

end O56

end MAIS05
