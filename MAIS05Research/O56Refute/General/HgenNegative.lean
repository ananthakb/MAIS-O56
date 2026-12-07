module

public import MAIS05Research.O56Refute.General.HessianBlock

/-!
# `prop:Hgen`: the negative directions on the normal space are the mass transfers

Paper `o56.tex`, §9, `prop:Hgen`, last clause: "on the normal space, the negative directions are the
`ℓd − 1` mass transfers `Σ_i ξ_i θ_i` with `Σ_i ξ_i = 0`". The normal space is read as `θ^⊥`, as in
the paper's proof ("On `θ^⊥`, `Σ ξ_i θ_i` is orthogonal to `θ` iff `Σ ξ_i = 0`").

`General/HessianBlock.lean` proves the ingredients (`eigenspace_neg_two_hessVec`,
`lagHess_nonneg_of_perp_neurons`, `finrank_massSpace`) but no single statement. Here, at every
configuration `θ = θ(𝓕)` (`d ≥ 1`, `SchurOrthogonal`, faithful `ρ`):

* `lagHess_comm`: the Hessian form is symmetric.
* `neg_eigvec_mem_massSpace` (eigenvector form): every eigenvector `h ≠ 0` of `H(θ)` with
  `h ⊥ θ` and negative eigenvalue `μ < 0` has `μ = −2` and is a mass transfer.
* `prop_Hgen_negative` (quadratic-form form, "the negative directions on `θ^⊥` are the mass
  transfers"):
  1. the mass transfers lie in `θ^⊥`, `H = −2` on them (`hᵀHh = −2‖h‖²`), and they form a space
     of dimension `ℓd − 1`;
  2. every `h ⊥ θ` splits orthogonally as `h = m + h'` with `m` a mass transfer, `h' ⊥ θ_i` for
     all `i`, and `hᵀHh = −2‖m‖² + h'ᵀHh'` with `h'ᵀHh' ≥ 0`;
  3. `H ≥ 0` on `θ^⊥ ∩ (mass transfers)^⊥`;
  4. every subspace of `θ^⊥` on which `H` is negative definite has dimension `≤ ℓd − 1`.
  So the negative index of `H` on `θ^⊥` is exactly `ℓd − 1`, realized by the mass transfers.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

namespace General

variable {G : Type} [Group G] [Fintype G] {d m : ℕ}

/-- The Hessian form `H(θ)[h, k]` is symmetric. (Used for `prop:Hgen` ("Hessian spectrum").) -/
lemma lagHess_comm (μ₀ : ℝ) (A : Finset ((G × G) × G)) (θ h k : Param G m) :
    lagHess μ₀ A θ h k = lagHess μ₀ A θ k h := by
  simp only [lagHess, marginH, logitH, real_inner_comm]
  congr 2
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The Hessian form is additive in its first argument. (Used for `prop:Hgen` ("Hessian
spectrum").) -/
lemma lagHess_add_left (μ₀ : ℝ) (A : Finset ((G × G) × G)) (θ a b k : Param G m) :
    lagHess μ₀ A θ (a + b) k = lagHess μ₀ A θ a k + lagHess μ₀ A θ b k := by
  simp only [← lagHessL_apply, map_add]

/-- The Hessian form is additive in its second argument. (Used for `prop:Hgen` ("Hessian
spectrum").) -/
lemma lagHess_add_right (μ₀ : ℝ) (A : Finset ((G × G) × G)) (θ k a b : Param G m) :
    lagHess μ₀ A θ k (a + b) = lagHess μ₀ A θ k a + lagHess μ₀ A θ k b := by
  rw [lagHess_comm, lagHess_add_left, lagHess_comm _ _ _ a, lagHess_comm _ _ _ b]

variable {ρ : OrthRep G d} {ι : Type*} [Fintype ι] {κ : ℝ} {p r : ι → Fin d → ℝ}
  {q : ι → Fin d → Fin d → ℝ} {e : Fin m ≃ ι × Fin d}
  [DecidableEq G] [Nontrivial G] [Nonempty ι]

/-- **`prop:Hgen`** ("Hessian spectrum"), eigenvector form of "on the normal space, the negative
directions are the mass transfers": at `θ = θ(𝓕)`, if `H(θ) h = μ h` (`hessVec`, the operator
representing `H(θ)`, `lagHess_eq_inner_hessVec`) with `h ≠ 0`, `h ⊥ θ` and `μ < 0`, then `μ = −2`
and `h` is a mass transfer `Σ_i ξ_i θ_i`, `Σ_i ξ_i = 0`. -/
theorem neg_eigvec_mem_massSpace (hS : SchurOrthogonal ρ) (hinj : Function.Injective ρ)
    (hd : 0 < d) (hF : BalancedRankOneFrame p r)
    (hq : ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0)
    (hκ : κ ^ 3 = (d : ℝ) ^ 2 / (2 * Fintype.card ι * ((d : ℝ) - chiMax ρ)))
    {μ : ℝ} (hμ : μ < 0) {h : Param G m} (h0 : h ≠ 0)
    (hh : hessVec ρ (configN p r q e) h = μ • h) (hθ : inner ℝ h (config ρ κ p r q e) = 0) :
    μ = -2 ∧ h ∈ massSpace (config ρ κ p r q e) := by
  have hμ2 : μ = -2 := by
    by_contra hne
    apply h0
    -- every block of `h` is a `μ`-eigenvector of `hessOp`, hence `0`
    have hb : ∀ j, blockProj ρ j h = 0 := by
      intro j
      have := congrArg (blockProj ρ j) hh
      rw [blockProj_hessVec hS hd, map_smul] at this
      have hmem : blockProj ρ j h ∈ (hessOp (configN p r q e j)).eigenspace μ :=
        Module.End.mem_eigenspace_iff.2 this
      rw [configN, (hessOp_spectrum (unit_p_dot hF _) (unit_q_dot hq _ _)
        (unit_r_dot hF _)).2.2.2.2.1 μ hne hμ.ne (by linarith) (by linarith)] at hmem
      exact hmem
    have hp : blockPerp ρ h = 0 := by
      have := congrArg (blockPerp ρ) hh
      rw [blockPerp_hessVec hS hd, map_smul] at this
      have h2 : (2 - μ) • blockPerp ρ h = 0 := by rw [sub_smul, this, sub_self]
      exact (smul_eq_zero.1 h2).resolve_left (by linarith)
    rw [eq_sum_add_perpPart ρ h, hp, add_zero]
    simp [hb]
  refine ⟨hμ2, ?_⟩
  subst hμ2
  exact ((eigenspace_neg_two_hessVec hS hinj hd hF hq hκ).2 h).1
    ⟨Module.End.mem_eigenspace_iff.2 hh, hθ⟩

/-- `θ_i = m_i + θ/(ℓd)` with `m_i = θ_i − θ/(ℓd)` a mass transfer. (Used for `prop:Hgen`
("Hessian spectrum").) -/
lemma neuronPart_eq_mass_add (hm : 0 < m) (θ : Param G m) (i : Fin m) :
    ∃ x ∈ massSpace θ, neuronPart θ i = x + (1 / (m : ℝ)) • θ := by
  refine ⟨massMap θ (Pi.single i 1 - fun _ ↦ 1 / (m : ℝ)), ⟨_, ?_, rfl⟩, ?_⟩
  · have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    refine LinearMap.mem_ker.2 ?_
    change ∑ j, ((Pi.single i (1 : ℝ) : Fin m → ℝ) j - 1 / (m : ℝ)) = 0
    rw [Finset.sum_sub_distrib, Finset.sum_pi_single']
    simp only [Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    ring
  · rw [map_sub, massMap_apply, massMap_apply]
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, ← Finset.smul_sum, sum_neuronPart]
    abel

/-- **`prop:Hgen`** ("Hessian spectrum"), last clause as one statement: "on the normal space
`θ^⊥`, the negative directions are the `ℓd − 1` mass transfers `Σ_i ξ_i θ_i`, `Σ_i ξ_i = 0`".
At `θ = θ(𝓕)`, with `H = H(θ)` the Hessian of the Lagrangian (`lagHess`) and `M = massSpace θ`:
1. `M ⊆ θ^⊥`, `hᵀHh = −2‖h‖²` on `M`, and `dim M = ℓd − 1`;
2. every `h ⊥ θ` is `h = x + h'` with `x ∈ M`, `h' ⊥ θ_i` for every neuron `i`, `⟪x, h'⟫ = 0`,
   `hᵀHh = −2‖x‖² + h'ᵀHh'` and `h'ᵀHh' ≥ 0`;
3. `hᵀHh ≥ 0` for every `h ⊥ θ` with `h ⊥ M`;
4. every subspace `W ⊆ θ^⊥` on which `H` is negative definite has `dim W ≤ ℓd − 1`.
(`ℓd − 1` is `Fintype.card ι * d - 1`, natural-number subtraction, exact since `ℓ, d ≥ 1`.) -/
theorem prop_Hgen_negative (hS : SchurOrthogonal ρ) (hinj : Function.Injective ρ) (hd : 0 < d)
    (hF : BalancedRankOneFrame p r)
    (hq : ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0)
    (hκ : κ ^ 3 = (d : ℝ) ^ 2 / (2 * Fintype.card ι * ((d : ℝ) - chiMax ρ))) :
    let θ := config ρ κ p r q e
    (∀ x ∈ massSpace θ, inner ℝ x θ = 0 ∧
      lagHess (mu0 ρ κ) (activeSet (Smax ρ)) θ x x = -2 * ‖x‖ ^ 2) ∧
    Module.finrank ℝ (massSpace θ) = Fintype.card ι * d - 1 ∧
    (∀ h : Param G m, inner ℝ h θ = 0 → ∃ x ∈ massSpace θ, ∃ h' : Param G m, h = x + h' ∧
      (∀ i, inner ℝ h' (neuronPart θ i) = 0) ∧ inner ℝ x h' = 0 ∧
      lagHess (mu0 ρ κ) (activeSet (Smax ρ)) θ h h
        = -2 * ‖x‖ ^ 2 + lagHess (mu0 ρ κ) (activeSet (Smax ρ)) θ h' h' ∧
      0 ≤ lagHess (mu0 ρ κ) (activeSet (Smax ρ)) θ h' h') ∧
    (∀ h : Param G m, inner ℝ h θ = 0 → (∀ x ∈ massSpace θ, inner ℝ h x = 0) →
      0 ≤ lagHess (mu0 ρ κ) (activeSet (Smax ρ)) θ h h) ∧
    (∀ W : Submodule ℝ (Param G m), (∀ h ∈ W, inner ℝ h θ = 0) →
      (∀ h ∈ W, h ≠ 0 → lagHess (mu0 ρ κ) (activeSet (Smax ρ)) θ h h < 0) →
      Module.finrank ℝ W ≤ Fintype.card ι * d - 1) := by
  intro θ
  have hm : m = Fintype.card ι * d := by
    rw [show m = Fintype.card (Fin m) from (Fintype.card_fin m).symm, Fintype.card_congr e,
      Fintype.card_prod, Fintype.card_fin]
  have hm1 : 0 < m := by rw [hm]; exact Nat.mul_pos Fintype.card_pos hd
  have hκ0 := (kappa_pos hinj hd hκ).ne'
  have hn : (0 : ℝ) < (Fintype.card G : ℝ) / d := by
    have : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  set c : ℝ := 3 * ((Fintype.card G : ℝ) / d) * κ ^ 2 with hc
  have hc0 : c ≠ 0 := by rw [hc]; positivity
  -- mass transfers: orthogonal to `θ`, `H = −2`
  have hM : ∀ x ∈ massSpace θ, inner ℝ x θ = 0 ∧
      lagHess (mu0 ρ κ) (activeSet (Smax ρ)) θ x x = -2 * ‖x‖ ^ 2 := by
    rintro _ ⟨ξ, hξ, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [inner_massMap_config hS hF hq, show ∑ i, ξ i = 0 from hξ, mul_zero]
    · rw [lagHess_massMap hS hinj hd hF hq hκ, real_inner_self_eq_norm_sq]
  have hHM : ∀ x ∈ massSpace θ, ∀ k,
      lagHess (mu0 ρ κ) (activeSet (Smax ρ)) θ x k = -2 * inner ℝ x k := by
    rintro _ ⟨ξ, -, rfl⟩ k
    exact lagHess_massMap hS hinj hd hF hq hκ ξ k
  -- the neurons `θ_i`
  have hθθ := inner_neuronPart_neuronPart (κ := κ) (e := e) hS hF hq
  -- decomposition of `h ⊥ θ`
  have hdec : ∀ h : Param G m, inner ℝ h θ = 0 → ∃ x ∈ massSpace θ, ∃ h' : Param G m,
      h = x + h' ∧ (∀ i, inner ℝ h' (neuronPart θ i) = 0) ∧ inner ℝ x h' = 0 ∧
      lagHess (mu0 ρ κ) (activeSet (Smax ρ)) θ h h
        = -2 * ‖x‖ ^ 2 + lagHess (mu0 ρ κ) (activeSet (Smax ρ)) θ h' h' ∧
      0 ≤ lagHess (mu0 ρ κ) (activeSet (Smax ρ)) θ h' h' := by
    intro h hh
    set ξ : Fin m → ℝ := fun i ↦ inner ℝ h (neuronPart θ i) / c with hξdef
    set x := massMap θ ξ with hx
    have hxM : x ∈ massSpace θ := by
      refine ⟨ξ, LinearMap.mem_ker.2 ?_, rfl⟩
      change ∑ i, inner ℝ h (neuronPart θ i) / c = 0
      rw [← Finset.sum_div, ← inner_sum, sum_neuronPart, hh, zero_div]
    have hxi : ∀ i, inner ℝ x (neuronPart θ i) = inner ℝ h (neuronPart θ i) := by
      intro i
      rw [hx, massMap_apply, sum_inner, Finset.sum_eq_single i]
      · rw [real_inner_smul_left, hθθ, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ← hc, hξdef]
        exact div_mul_cancel₀ _ hc0
      · intro j _ hji
        rw [real_inner_smul_left, hθθ, ite_eq_right_iff.mpr (fun h ↦ absurd h hji), mul_zero]
      · simp
    have hperp : ∀ i, inner ℝ (h - x) (neuronPart θ i) = 0 := fun i ↦ by
      rw [inner_sub_left, hxi, sub_self]
    have hmassperp : ∀ (ζ : Fin m → ℝ) (y : Param G m), (∀ i, inner ℝ y (neuronPart θ i) = 0) →
        inner ℝ (massMap θ ζ) y = 0 := by
      intro ζ y hy
      rw [massMap_apply, sum_inner]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [real_inner_smul_left, real_inner_comm, hy, mul_zero]
    have hxh' : inner ℝ x (h - x) = 0 := hmassperp ξ _ hperp
    refine ⟨x, hxM, h - x, by abel, hperp, hxh', ?_,
      lagHess_nonneg_of_perp_neurons hS hinj hd hF hq hκ hperp⟩
    have e1 : h = x + (h - x) := by abel
    conv_lhs => rw [e1]
    rw [lagHess_add_left, lagHess_add_right, lagHess_add_right, hHM x hxM, hHM x hxM,
      lagHess_comm, hHM x hxM, hxh',
      real_inner_self_eq_norm_sq]
    ring
  refine ⟨hM, finrank_massSpace hS hinj hd hF hq hκ, hdec, ?_, ?_⟩
  · intro h hh hhM
    obtain ⟨x, hxM, h', rfl, hperp, hxh', hH, hpos⟩ := hdec h hh
    have hx0 : x = 0 := by
      have := hhM x hxM
      rw [inner_add_left, real_inner_comm x h', hxh', add_zero] at this
      exact inner_self_eq_zero.1 this
    rw [hH, hx0, norm_zero]
    linarith
  · intro W hWθ hWneg
    -- `x ↦ (⟪x, θ_i⟫)_i` is injective on `W` with values in `{Σ y_i = 0}`
    let f : W →ₗ[ℝ] LinearMap.ker (sumL m) :=
      { toFun := fun x ↦ ⟨fun i ↦ inner ℝ (x : Param G m) (neuronPart θ i), by
          refine LinearMap.mem_ker.2 ?_
          change ∑ i, inner ℝ (x : Param G m) (neuronPart θ i) = 0
          rw [← inner_sum, sum_neuronPart]
          exact hWθ _ x.2⟩
        map_add' := fun x y ↦ by ext i; simp [inner_add_left]
        map_smul' := fun c x ↦ by ext i; simp [real_inner_smul_left] }
    have hinjf : Function.Injective f := by
      refine (injective_iff_map_eq_zero f).2 fun x hx ↦ ?_
      have hperp : ∀ i, inner ℝ (x : Param G m) (neuronPart θ i) = 0 := fun i ↦
        congrFun (congrArg Subtype.val hx) i
      by_contra hx0
      have hx0' : (x : Param G m) ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
      have h1 := hWneg _ x.2 hx0'
      have h2 := lagHess_nonneg_of_perp_neurons hS hinj hd hF hq hκ hperp
      exact absurd h2 (not_le.2 h1)
    have hker : Module.finrank ℝ (LinearMap.ker (sumL m)) = m - 1 := by
      have h := LinearMap.finrank_range_add_finrank_ker (sumL m)
      have hr : LinearMap.range (sumL m) = ⊤ := LinearMap.range_eq_top.2 fun t ↦
        ⟨Pi.single ⟨0, hm1⟩ t, by simp [sumL]⟩
      rw [hr, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
      omega
    have := LinearMap.finrank_le_finrank_of_injective hinjf
    rw [hker] at this
    calc Module.finrank ℝ W ≤ m - 1 := this
      _ = Fintype.card ι * d - 1 := by rw [hm]

end General

end O56

end MAIS05
