module

public import MAIS05.Sanity

/-!
# MAIS-O5(b): the two answers are mutually exclusive

We prove `¬ (O5bDeterministicAt … ∧ O5bRandomAt …)`. This is a check that the two propositions
of part (b) are not junk: if both could hold at once (e.g. vacuously), the formalization of
"decide whether `μ_∞` is a point mass" would be meaningless.

The proof needs the key-set events `{θ₀ | K_ε(θ(t)) = S}` to be measurable, so that `μ_t` is
additive on them. That in turn needs:

* `irrChar_finite`: `G` has finitely many irreducible characters (via character orthogonality,
  `FDRep.char_orthonormal`, which makes them linearly independent in `G → ℂ`);
* `measurable_beta`, `measurable_classWeight`: spectral weights are Borel in `θ`;
* `measurableSet_keySet_eq`: hence each event `{θ | K_ε(θ) = S}` is Borel.

What is *not* proved (and cannot be, without solving the problem) is that one of the two answers
holds: see the module docstring of `MAIS05.Problem`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped ComplexConjugate ENNReal

namespace MAIS05

variable {G : Type} [Group G] [Fintype G]

/-! ## Finitely many irreducible characters -/

/-- Character orthogonality in the form used below: for irreducible characters `χ, ψ`,
`∑_h χ(h) ψ(h⁻¹) = |G|` if `χ = ψ` and `0` otherwise. -/
lemma sum_irrChar_mul_inv {χ ψ : G → ℂ} (hχ : χ ∈ IrrChar G) (hψ : ψ ∈ IrrChar G) :
    ∑ h, χ h * ψ h⁻¹ = if χ = ψ then (Nat.card G : ℂ) else 0 := by
  have hG : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hG
  obtain ⟨V, hV, rfl⟩ := hχ
  obtain ⟨W, hW, rfl⟩ := hψ
  split_ifs with h
  · rw [← h]
    have := FDRep.char_orthonormal V V
    rw [ite_eq_left ⟨CategoryTheory.Iso.refl V⟩] at this
    field_simp at this
    exact this
  · have := FDRep.char_orthonormal V W
    rw [ite_eq_right (fun ⟨i⟩ ↦ h (FDRep.char_iso i))] at this
    simpa [hG] using this

variable (G) in
/-- A finite group has finitely many irreducible characters. -/
lemma irrChar_finite : (IrrChar G).Finite := by
  classical
  refine LinearIndependent.setFinite (R := ℂ) ?_
  rw [linearIndependent_iff']
  intro s c hs i hi
  have h1 := congrArg (fun f : G → ℂ ↦ ∑ h, f h * (i : G → ℂ) h⁻¹) hs
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, Finset.sum_mul, mul_assoc] at h1
  rw [Finset.sum_comm] at h1
  simp_rw [← Finset.mul_sum, sum_irrChar_mul_inv (Subtype.prop _) i.2] at h1
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [ite_eq_right (Subtype.val_injective.ne hj),
    mul_zero]) (fun h ↦ absurd hi h), ite_eq_left rfl] at h1
  have hG : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  exact (mul_eq_zero.1 h1).resolve_right hG

variable (G) in
/-- `𝓡(G)` is finite. -/
lemma RG_finite : (RG G).Finite :=
  ((irrChar_finite G).image conjClass).subset fun _ ⟨χ, hχ, hT⟩ ↦ ⟨χ, hχ.1, hT.symm⟩

/-! ## Measurability of spectral weights and key-set events -/

lemma Activation.continuous_fn (σ : Activation) : Continuous σ.fn := by
  cases σ
  · exact continuous_pow 2
  · exact continuous_id.max continuous_const

omit [Group G] [Fintype G] in
lemma continuous_logit (σ : Activation) (m : ℕ) (a b c : G) :
    Continuous fun θ : Param G m ↦ logit σ θ a b c := by
  have hσ := σ.continuous_fn
  unfold logit u v w
  fun_prop

omit [Group G] in
lemma continuous_centeredLogit (σ : Activation) (m : ℕ) :
    Continuous fun θ : Param G m ↦ centeredLogit σ θ := by
  refine continuous_pi fun x ↦ ?_
  have := continuous_logit (G := G) σ m
  unfold centeredLogit
  fun_prop

/-- `β` as a function of the centered logits. -/
private def betaOf (χ : G → ℂ) (ℓ : G × G × G → ℝ) : ℂ :=
  open scoped Classical in
  if ℓ = 0 then 0
  else l2inner (fun x ↦ (ℓ x : ℂ)) (psi χ) / ((l2norm (fun x ↦ (ℓ x : ℂ)) * l2norm (psi χ) : ℝ) : ℂ)

private lemma measurable_betaOf (χ : G → ℂ) : Measurable (betaOf χ) := by
  classical
  unfold betaOf l2inner l2norm
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  fun_prop

lemma measurable_beta (σ : Activation) (m : ℕ) (χ : G → ℂ) :
    Measurable fun θ : Param G m ↦ beta σ θ χ := by
  have : (fun θ : Param G m ↦ beta σ θ χ) = betaOf χ ∘ fun θ ↦ centeredLogit σ θ := by
    funext θ; simp only [beta, betaOf, Function.comp]
  rw [this]
  exact (measurable_betaOf χ).comp (continuous_centeredLogit σ m).measurable

lemma measurable_classWeight (σ : Activation) (m : ℕ) {T : Set (G → ℂ)} (hT : T.Finite) :
    Measurable fun θ : Param G m ↦ classWeight σ θ T := by
  simp only [classWeight, finsum_mem_eq_finite_toFinset_sum _ hT]
  refine Measurable.sqrt (Finset.measurable_sum _ fun χ _ ↦ ?_)
  exact ((measurable_beta σ m χ).norm).pow_const 2

omit [Group G] [Fintype G] in
lemma conjClass_finite (χ : G → ℂ) : (conjClass χ).Finite :=
  (Set.finite_singleton _).insert _

/-- `K_ε(θ) = S` is a Borel condition on `θ`. -/
lemma measurableSet_keySet_eq (σ : Activation) (m : ℕ) (ε : ℝ) (S : Set (Set (G → ℂ))) :
    MeasurableSet {θ : Param G m | keySet σ θ ε = S} := by
  by_cases hS : S ⊆ RG G
  · have : {θ : Param G m | keySet σ θ ε = S} =
        ⋂ T ∈ RG G, {θ | T ∈ S ↔ ε ≤ classWeight σ θ T} := by
      ext θ
      simp only [mem_ofPred_eq, mem_iInter]
      constructor
      · rintro rfl T hT
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hT, h⟩⟩
      · intro h
        ext T
        exact ⟨fun hT ↦ (h T hT.1).2 hT.2, fun hT ↦ ⟨hS hT, (h T (hS hT)).1 hT⟩⟩
    rw [this]
    refine (RG_finite G).measurableSet_biInter fun T hT ↦ ?_
    obtain ⟨χ, -, rfl⟩ := hT
    have hm : MeasurableSet {θ : Param G m | ε ≤ classWeight σ θ (conjClass χ)} :=
      measurableSet_le measurable_const (measurable_classWeight σ m (conjClass_finite χ))
    by_cases hTS : conjClass χ ∈ S
    · simpa [hTS] using hm
    · convert hm.compl using 1
      ext θ
      simp [hTS]
  · have : {θ : Param G m | keySet σ θ ε = S} = ∅ := by
      ext θ
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro rfl
      exact hS (keySet_subset_RG σ θ ε)
    rw [this]
    exact MeasurableSet.empty

/-! ## Mutual exclusivity -/

/-- Two different key-set values have total `μ_t`-mass at most `1` (for `t ≥ 0`). -/
lemma selectionLaw_add_le_one {σ : Activation} {m : ℕ} {lam : ℝ} (τ : ℝ)
    {Φ : ℝ → Param G m → Param G m} (hΦ : TrainingSelection G σ m lam Φ) (ε : ℝ) {t : ℝ}
    (ht : 0 ≤ t) {S S' : Set (Set (G → ℂ))} (hSS' : S ≠ S') :
    selectionLaw G σ m τ Φ ε t S + selectionLaw G σ m τ Φ ε t S' ≤ 1 := by
  have hmeas : MeasurableSet {θ₀ | keySet σ (Φ t θ₀) ε = S} :=
    (hΦ.meas t ht) (measurableSet_keySet_eq σ m ε S)
  have hdisj : Disjoint {θ₀ | keySet σ (Φ t θ₀) ε = S} {θ₀ | keySet σ (Φ t θ₀) ε = S'} :=
    Set.disjoint_left.2 fun θ₀ h h' ↦ hSS' (h.symm.trans h')
  rw [selectionLaw, selectionLaw, ← measure_union' hdisj hmeas]
  exact prob_le_one

/-- If `μ_t({S₀}) → 1` and `μ_t({S}) → p` with `S ≠ S₀`, then `p = 0`. -/
lemma limit_eq_zero_of_tendsto_one {σ : Activation} {m : ℕ} {lam : ℝ} (τ : ℝ)
    {Φ : ℝ → Param G m → Param G m} (hΦ : TrainingSelection G σ m lam Φ) (ε : ℝ)
    {S₀ S : Set (Set (G → ℂ))} (hS : S ≠ S₀) {p : ℝ≥0∞}
    (h₀ : Tendsto (fun t ↦ selectionLaw G σ m τ Φ ε t S₀) atTop (𝓝 1))
    (h : Tendsto (fun t ↦ selectionLaw G σ m τ Φ ε t S) atTop (𝓝 p)) : p = 0 := by
  have hle : 1 + p ≤ 1 := le_of_tendsto (h₀.add h)
    ((eventually_ge_atTop 0).mono fun t ht ↦ selectionLaw_add_le_one τ hΦ ε ht hS.symm)
  have : 1 + p ≤ 1 + 0 := by simpa using hle
  exact nonpos_iff_eq_zero.1 ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).1 this)

/-- **The two answers to MAIS-O5(b) are mutually exclusive.** -/
theorem not_deterministic_and_random (σ : Activation) (m : ℕ) (lam τ : ℝ) :
    ¬ (O5bDeterministicAt G σ m lam τ ∧ O5bRandomAt G σ m lam τ) := by
  rintro ⟨⟨⟨Φ, hΦ⟩, hDet⟩, ⟨-, hRand⟩⟩
  obtain ⟨ε, -, -, ⟨-, S₀, -, h₀⟩, ⟨-, S, -, S', -, hSS', p, p', hp, hp', hS, hS'⟩⟩ :=
    (hDet Φ hΦ).exists_and (hRand Φ hΦ)
  by_cases h : S = S₀
  · subst h
    exact hp'.ne' (limit_eq_zero_of_tendsto_one τ hΦ ε (Ne.symm hSS') h₀ hS')
  · exact hp.ne' (limit_eq_zero_of_tendsto_one τ hΦ ε h h₀ hS)

lemma ForAeSmallEps.mono {P Q : ℝ → Prop} (h : ForAeSmallEps P) (hPQ : ∀ ε, P ε → Q ε) :
    ForAeSmallEps Q := by
  obtain ⟨ε₀, h0, h1, hP⟩ := h
  exact ⟨ε₀, h0, h1, hP.mono hPQ⟩

/-- The uniform random answer to MAIS-O5(b) is a (strong) negative answer. -/
theorem O5bRandomAt.notDeterministic {σ : Activation} {m : ℕ} {lam τ : ℝ}
    (h : O5bRandomAt G σ m lam τ) : O5bNotDeterministicAt G σ m lam τ :=
  ⟨⟨h.1, fun Φ hΦ ↦ (h.2 Φ hΦ).mono fun _ hε ↦ hε.1⟩,
    fun hD ↦ not_deterministic_and_random σ m lam τ ⟨hD, h⟩⟩

/-- Under part (a), the positive and the negative answer to MAIS-O5(b) are exhaustive, so "decide"
is well posed. -/
theorem O5bDeterministicAt_or_notDeterministic {σ : Activation} {m : ℕ} {lam τ : ℝ}
    (h : O5aAt G σ m lam τ) :
    O5bDeterministicAt G σ m lam τ ∨ O5bNotDeterministicAt G σ m lam τ := by
  by_cases hD : O5bDeterministicAt G σ m lam τ
  · exact Or.inl hD
  · exact Or.inr ⟨h, hD⟩

open scoped Classical in
/-- **Degeneracy of the literal fixed-`ε` reading of (c).** If the threshold `ε` exceeds every
attainable class weight, so that `K_ε(θ) = ∅` for all `θ`, then `μ_∞ = δ_∅` and `O5cAt` holds as
soon as selections exist. No training dynamics are involved. -/
theorem O5cAt_of_forall_keySet_eq_empty {σ : Activation} {m : ℕ} {lam τ ε : ℝ}
    (hsel : SelectionsExist G σ m lam) (hK : ∀ θ : Param G m, keySet σ θ ε = ∅) :
    O5cAt G σ m lam τ ε (fun S ↦ if S = ∅ then 1 else 0) := by
  refine ⟨hsel, fun Φ _ S _ ↦ ?_⟩
  have hconst : ∀ t, selectionLaw G σ m τ Φ ε t S = if S = ∅ then 1 else 0 := by
    intro t
    by_cases hS : S = ∅
    · subst hS
      simp [selectionLaw, hK]
    · have : {θ₀ | keySet σ (Φ t θ₀) ε = S} = ∅ := by
        ext θ₀
        simp only [hK, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact Ne.symm hS
      simp [selectionLaw, this, hS]
  simp_rw [hconst]
  exact tendsto_const_nhds

end MAIS05
