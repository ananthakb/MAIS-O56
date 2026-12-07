module

public import MAIS05Research.O56Refute.General.Config
public import MAIS05Research.KeySet

/-!
# Beyond `S₃`, part 5: class weights of single-irrep configurations (`thm:config`(4))

Paper: `paper/o56.tex`, `thm:config`(4): `ℓ̃_θ = f_θ`, `b_{[ρ]}(θ) = 1` and `b_T(θ) = 0` for every
`T ∈ 𝓡(G) ∖ {[ρ]}`.

* `thm_config_4_rho`: `b_{[ρ]}(θ(𝓕)) = 1`, with `[ρ] = conjClass χ` (`= {χ}`, `χ` real).
* `thm_config_4_other`: `b_T(θ(𝓕)) = 0` for `T ∈ 𝓡(G)`, `T ≠ [ρ]`, under the hypothesis that the
  complexified character `χ` lies in `IrrChar G` (it is the character of a simple `FDRep ℂ G`),
  which is what "absolutely irreducible" means; it is used through Mathlib's
  `FDRep.char_orthonormal`. This hypothesis is not an extra assumption of `thm:config`(4): it is
  derived from `SchurOrthogonal ρ` in `General/CharBridge.lean` (`chiC_mem_irrChar`), and
  `thm_config_4_other'` there states `thm:config`(4) with the paper's hypotheses only.
* `centeredLogit_config_ne`: `ℓ̃_θ ≠ 0`.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

namespace General

variable {G : Type} [Group G] [Fintype G] {d m : ℕ}

/-- The complexified character `g ↦ (χ(g) : ℂ)`. -/
def chiC (ρ : OrthRep G d) (g : G) : ℂ := (chi ρ g : ℂ)

lemma conj_chiC (ρ : OrthRep G d) : (fun g ↦ (starRingEnd ℂ) (chiC ρ g)) = chiC ρ := by
  funext g; simp [chiC]

/-- A normalized correlation equals `1` when the centred logits are a positive multiple of the
(real) template. -/
lemma beta_eq_one_of_eq_smul {θ : Param G m} (χ : G → ℂ) (f : G × G × G → ℝ)
    (hψ : ∀ x, psi χ x = (f x : ℂ)) {c : ℝ} (hc : 0 < c)
    (hcl : ∀ x, centeredLogit .quad θ x = c * f x) (hf : f ≠ 0) : beta .quad θ χ = 1 := by
  have hcl' : centeredLogit .quad θ = fun x ↦ c * f x := funext hcl
  have hne : centeredLogit .quad θ ≠ 0 := by
    rw [hcl']; intro h; apply hf; funext x
    have := congrFun h x
    simpa [hc.ne'] using this
  unfold beta
  simp only [hne, ↓reduceIte]
  rw [hcl']
  have hpsi : psi χ = fun x ↦ ((f x : ℝ) : ℂ) := funext hψ
  rw [hpsi, l2inner_real_smul, l2norm_real_smul hc.le]
  have hS : 0 < l2norm (fun x ↦ (f x : ℂ)) := by
    rcases (Real.sqrt_nonneg _).lt_or_eq with h | h
    · exact h
    · exact absurd (l2norm_eq_zero h.symm) hf
  have hinner : l2inner (fun x ↦ (f x : ℂ)) (fun x ↦ (f x : ℂ))
      = ((l2norm (fun x ↦ (f x : ℂ)) ^ 2 : ℝ) : ℂ) := by
    simp only [l2inner, l2norm]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Complex.conj_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    push_cast; ring
  rw [hinner]
  have : ((c * l2norm (fun x ↦ (f x : ℂ)) * l2norm (fun x ↦ (f x : ℂ)) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : c * l2norm (fun x ↦ (f x : ℂ)) * l2norm (fun x ↦ (f x : ℂ)) ≠ 0)
  rw [div_eq_one_iff_eq this]
  push_cast; ring

/-- The normalized correlation vanishes when the template is orthogonal to the character of the
centred logits. -/
lemma beta_eq_zero_of_orth {θ : Param G m} (φ : G → ℝ) {c : ℝ}
    (hcl : ∀ x, centeredLogit .quad θ x = c * φ (x.1 * x.2.1 * x.2.2⁻¹)) (χ' : G → ℂ)
    (horth : ∑ g, (φ g : ℂ) * (starRingEnd ℂ) (χ' g) = 0) : beta .quad θ χ' = 0 := by
  unfold beta
  split_ifs
  · rfl
  · have : l2inner (fun x ↦ (centeredLogit .quad θ x : ℂ)) (psi χ') = 0 := by
      simp only [l2inner, psi, hcl, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      have key : ∑ x, ((c * φ (a * b * x⁻¹) : ℝ) : ℂ) * (starRingEnd ℂ) (χ' (a * b * x⁻¹))
          = (c : ℂ) * ∑ g, (φ g : ℂ) * (starRingEnd ℂ) (χ' g) := by
        rw [← sum_mul_inv_c a b (fun g ↦ (φ g : ℂ) * (starRingEnd ℂ) (χ' g)), Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        push_cast; ring
      rw [key, horth, mul_zero]
    rw [this, zero_div]

section Theorem

variable [DecidableEq G] [Nontrivial G] {ρ : OrthRep G d} {ι : Type*} [Fintype ι] [Nonempty ι]
  {κ : ℝ} {p r : ι → Fin d → ℝ} {q : ι → Fin d → Fin d → ℝ} {e : Fin m ≃ ι × Fin d}

/-- `ℓ̃_θ ≠ 0` for `θ = θ(𝓕)`. -/
theorem centeredLogit_config_ne (hS : SchurOrthogonal ρ) (hinj : Function.Injective ρ)
    (hd : 2 ≤ d) (hF : BalancedRankOneFrame p r)
    (hq : ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0)
    (hκ : κ ^ 3 = (d : ℝ) ^ 2 / (2 * Fintype.card ι * ((d : ℝ) - chiMax ρ))) :
    centeredLogit .quad (config ρ κ p r q e) ≠ 0 := by
  intro h
  have := congrFun h (1, 1, 1)
  rw [thm_config_4_centered hS hinj hd hF hq hκ] at this
  have hlt := chiMax_lt ρ hinj
  simp only [mul_one, inv_one, chi_one, Pi.zero_apply] at this
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  rw [div_eq_zero_iff] at this
  rcases this with h1 | h1 <;> linarith

/-- **`thm:config`(4)**: `b_{[ρ]}(θ(𝓕)) = 1`. -/
theorem thm_config_4_rho (hS : SchurOrthogonal ρ) (hinj : Function.Injective ρ)
    (hd : 2 ≤ d) (hF : BalancedRankOneFrame p r)
    (hq : ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0)
    (hκ : κ ^ 3 = (d : ℝ) ^ 2 / (2 * Fintype.card ι * ((d : ℝ) - chiMax ρ))) :
    classWeight .quad (config ρ κ p r q e) (conjClass (chiC ρ)) = 1 := by
  have hlt := chiMax_lt ρ hinj
  have hb : beta .quad (config ρ κ p r q e) (chiC ρ) = 1 := by
    refine beta_eq_one_of_eq_smul (chiC ρ) (fun x ↦ chi ρ (x.1 * x.2.1 * x.2.2⁻¹))
      (fun x ↦ rfl) (c := 1 / ((d : ℝ) - chiMax ρ)) (by apply div_pos one_pos; linarith)
      (fun x ↦ by rw [thm_config_4_centered hS hinj hd hF hq hκ]; ring) ?_
    intro h
    have := congrFun h (1, 1, 1)
    simp only [mul_one, inv_one, chi_one, Pi.zero_apply] at this
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    linarith
  rw [classWeight, conjClass, conj_chiC, Set.pair_eq_singleton, finsum_mem_singleton, hb]
  simp

/-- Orthogonality of `χ` to every other irreducible character (from Mathlib's
`FDRep.char_orthonormal`): `Σ_g χ(g) χ'(g) = 0`. -/
lemma sum_chiC_mul_eq_zero (hirr : chiC ρ ∈ IrrChar G) {χ' : G → ℂ} (hχ' : χ' ∈ IrrChar G)
    (hne : χ' ≠ chiC ρ) : ∑ g, chiC ρ g * χ' g = 0 := by
  classical
  obtain ⟨V, hV, hVc⟩ := hirr
  obtain ⟨W, hW, hWc⟩ := hχ'
  have : Invertible ((Nat.card G : ℂ)) :=
    invertibleOfNonzero (by exact_mod_cast (Nat.card_pos (α := G)).ne')
  have h := FDRep.char_orthonormal V W
  have hiso : ¬ Nonempty (V ≅ W) := by
    rintro ⟨i⟩
    exact hne (by rw [← hWc, ← hVc, FDRep.char_iso i])
  simp only [hiso, ↓reduceIte] at h
  rw [hVc, hWc] at h
  have hn : (Nat.card G : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (Nat.card_pos (α := G)).ne')
  have h2 : ∑ g, chiC ρ g * χ' g⁻¹ = 0 := by
    have := (mul_eq_zero.1 h).resolve_left hn
    exact_mod_cast this
  rw [← Equiv.sum_comp (Equiv.inv G)] at h2
  simpa [chiC, chi_inv] using h2

/-- **`thm:config`(4)**: `b_T(θ(𝓕)) = 0` for every `T ∈ 𝓡(G)` other than `[ρ]`, assuming the
complexified character of `ρ` is an irreducible character (`hirr`). -/
theorem thm_config_4_other (hS : SchurOrthogonal ρ) (hinj : Function.Injective ρ)
    (hd : 2 ≤ d) (hF : BalancedRankOneFrame p r)
    (hq : ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0)
    (hκ : κ ^ 3 = (d : ℝ) ^ 2 / (2 * Fintype.card ι * ((d : ℝ) - chiMax ρ)))
    (hirr : chiC ρ ∈ IrrChar G) {T : Set (G → ℂ)} (hT : T ∈ RG G)
    (hTne : T ≠ conjClass (chiC ρ)) :
    classWeight .quad (config ρ κ p r q e) T = 0 := by
  obtain ⟨χ', ⟨hχ'irr, -⟩, rfl⟩ := hT
  have hne : χ' ≠ chiC ρ := by
    rintro rfl; exact hTne rfl
  have horth := sum_chiC_mul_eq_zero hirr hχ'irr hne
  have hcl : ∀ x, centeredLogit .quad (config ρ κ p r q e) x
      = (1 / ((d : ℝ) - chiMax ρ)) * chi ρ (x.1 * x.2.1 * x.2.2⁻¹) := fun x ↦ by
    rw [thm_config_4_centered hS hinj hd hF hq hκ]; ring
  have hb : ∀ ψ ∈ conjClass χ', beta .quad (config ρ κ p r q e) ψ = 0 := by
    rintro ψ (rfl | rfl)
    · refine beta_eq_zero_of_orth (chi ρ) hcl _ ?_
      have : ∑ g, (chi ρ g : ℂ) * (starRingEnd ℂ) (ψ g)
          = (starRingEnd ℂ) (∑ g, chiC ρ g * ψ g) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun g _ ↦ by simp [chiC]
      rw [this, horth, map_zero]
    · refine beta_eq_zero_of_orth (chi ρ) hcl _ ?_
      simpa [chiC] using horth
  rw [classWeight, finsum_mem_congr rfl (fun ψ hψ ↦ by rw [hb ψ hψ]),
    finsum_mem_eq_zero_of_forall_eq_zero (fun _ _ ↦ by simp)]
  simp

end Theorem

end General

end O56

end MAIS05
