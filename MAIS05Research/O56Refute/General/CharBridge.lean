module

public import MAIS05Research.O56Refute.General.Weights

/-!
# Beyond `S₃`: Schur orthogonality makes the complexified character irreducible

Paper: `paper/o56.tex`, §9 "Single-irrep configurations": `ρ : G → O(d)` is a faithful
irreducible representation *of real type*. The development encodes "irreducible of real type"
by the hypothesis `SchurOrthogonal ρ` (`General/Rep.lean`), while `thm_config_4_other`
(`General/Weights.lean`) additionally assumed that the complexified character lies in the
project's `IrrChar G` (the character of a simple object of `FDRep ℂ G`).

This file removes that extra hypothesis:

* `rhoC ρ`: the complexification of `ρ`, a representation of `G` on `ℂ^d`, and `FDRep.of`;
* `character_rhoC`: its character is `chiC ρ = (tr ρ(·) : ℂ)`;
* `chiC_mem_irrChar`: if `SchurOrthogonal ρ` and `d > 0`, then `chiC ρ ∈ IrrChar G`. The proof
  is Mathlib's criterion `FDRep.simple_iff_char_is_norm_one` (`Σ_g χ(g)χ(g⁻¹) = |G|`), fed with
  `Σ_g χ(g)² = |G|` (`SchurOrthogonal.sum_chi_sq`) and `χ(g⁻¹) = χ(g)` (`chi_inv`);
* `thm_config_4_other'`: `thm:config`(4) (`b_T(θ(𝓕)) = 0` for `T ∈ 𝓡(G) ∖ {[ρ]}`) with no
  hypothesis beyond those of the paper.
-/

@[expose] public noncomputable section

open Finset CategoryTheory

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

namespace General

variable {G : Type} [Group G] [Fintype G] {d : ℕ}

/-- The matrices `ρ(g)` with complex entries, as a monoid hom. -/
def rhoMatC (ρ : OrthRep G d) : G →* Matrix (Fin d) (Fin d) ℂ :=
  (Complex.ofRealHom.mapMatrix :
      Matrix (Fin d) (Fin d) ℝ →+* Matrix (Fin d) (Fin d) ℂ).toMonoidHom.comp
    ((Matrix.orthogonalGroup (Fin d) ℝ).subtype.comp ρ)

/-- Auxiliary lemma for `thm:config`(4) (Single-irrep configurations). -/
lemma rhoMatC_apply (ρ : OrthRep G d) (g : G) :
    rhoMatC ρ g = (mat ρ g).map (fun x : ℝ ↦ (x : ℂ)) := rfl

/-- The complexification `ρ_ℂ : G → GL(ℂ^d)` of `ρ`. -/
def rhoC (ρ : OrthRep G d) : Representation ℂ G (Fin d → ℂ) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin d) (Fin d) ℂ ≃ₐ[ℂ] _).toAlgHom.toRingHom.toMonoidHom.comp
    (rhoMatC ρ)

/-- The complexification as an object of `FDRep ℂ G`. -/
def rhoFD (ρ : OrthRep G d) : FDRep ℂ G := FDRep.of (rhoC ρ)

/-- The character of the complexification is `chiC ρ`. Used for the bridge
`SchurOrthogonal → IrrChar` (`thm:config`(4)). -/
theorem character_rhoFD (ρ : OrthRep G d) : (rhoFD ρ).character = chiC ρ := by
  funext g
  rw [FDRep.character, rhoFD, FDRep.of_ρ']
  change LinearMap.trace ℂ (Fin d → ℂ) (rhoMatC ρ g).mulVecLin = _
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin d)), LinearMap.toMatrix_eq_toMatrix',
    Matrix.toMatrix'_mulVecLin, rhoMatC_apply, chiC, chi, Matrix.trace, Matrix.trace]
  simp [Matrix.diag]

/-- **Bridge (`thm:config`(4)): Schur orthogonality implies irreducibility.** If the orthogonal
representation `ρ : G → O(d)` (`d ≥ 1`) satisfies the Schur orthogonality relations
(`SchurOrthogonal ρ`, the development's encoding of "irreducible of real type"), then its
complexification is a simple object of `FDRep ℂ G`, so the complexified character `chiC ρ`
belongs to `IrrChar G`. -/
theorem chiC_mem_irrChar {ρ : OrthRep G d} (hS : SchurOrthogonal ρ) (hd : 0 < d) :
    chiC ρ ∈ IrrChar G := by
  have : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast (Nat.card_pos (α := G)).ne'⟩
  refine ⟨rhoFD ρ, ?_, character_rhoFD ρ⟩
  rw [FDRep.simple_iff_char_is_norm_one, character_rhoFD, Nat.card_eq_fintype_card]
  have h := hS.sum_chi_sq hd
  simp only [chiC, chi_inv]
  exact_mod_cast (by simpa [sq] using h)

variable [DecidableEq G] [Nontrivial G] {ρ : OrthRep G d} {ι : Type*} [Fintype ι] [Nonempty ι]
  {κ : ℝ} {p r : ι → Fin d → ℝ} {q : ι → Fin d → Fin d → ℝ} {m : ℕ} {e : Fin m ≃ ι × Fin d}

/-- **`thm:config`(4)** ("Single-irrep configurations"), second part, with exactly the paper's
hypotheses: for a faithful orthogonal `ρ` of real type (`SchurOrthogonal ρ`), `d ≥ 2`, a balanced
rank-one frame, orthonormal hidden bases and `κ³ = d²/(2ℓ(d − χ_max))`,
`b_T(θ(𝓕)) = 0` for every `T ∈ 𝓡(G)` other than `[ρ]`. (This is `thm_config_4_other` with the
irreducibility hypothesis discharged by `chiC_mem_irrChar`.) -/
theorem thm_config_4_other' (hS : SchurOrthogonal ρ) (hinj : Function.Injective ρ)
    (hd : 2 ≤ d) (hF : BalancedRankOneFrame p r)
    (hq : ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0)
    (hκ : κ ^ 3 = (d : ℝ) ^ 2 / (2 * Fintype.card ι * ((d : ℝ) - chiMax ρ)))
    {T : Set (G → ℂ)} (hT : T ∈ RG G) (hTne : T ≠ conjClass (chiC ρ)) :
    classWeight .quad (config ρ κ p r q e) T = 0 :=
  thm_config_4_other hS hinj hd hF hq hκ (chiC_mem_irrChar hS (by omega)) hT hTne

end General

end O56

end MAIS05
