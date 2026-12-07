module

public import MAIS05Research.O56Refute.Structure.Dihedral

/-!
# Prop. `prop:Dn` is not vacuous: `ρ₁` is faithful on every `D_n`

`noAliasing_Dn` (`Structure/Dihedral.lean`) assumes a faithful `ρ_k : D_n → O(2)` with `n ≥ 7`.
This file shows that the hypothesis is satisfiable: `injective_rhoD_one` (`ρ₁` is faithful on
`D_n` for every `n ≥ 1`), hence `noAliasing_D7` and `noAliasing_Dn_one` are unconditional
instances of `prop:Dn`.
-/

@[expose] public noncomputable section

open Real DihedralGroup

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

namespace GenExt

open Alias Dihedral

/-- **`ρ₁` is faithful on `D_n`** (`n ≥ 1`): the hypothesis of `prop:Dn` is satisfiable. -/
theorem injective_rhoD_one (n : ℕ) [NeZero n] : Function.Injective (rhoD n 1) := by
  rw [injective_iff_map_eq_one]
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rintro (i | i) h
  · -- `r i ↦ R(2πi/n) = 1` forces `i = 0`
    have h00 := congrFun (congrFun h 0) 0
    rw [rhoD_r] at h00
    simp only [rotM, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.one_apply_eq] at h00
    obtain ⟨z, hz⟩ := (Real.cos_eq_one_iff _).1 h00
    have hv : (i.val : ℝ) < n := by exact_mod_cast ZMod.val_lt i
    have hv0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    have hz' : (z : ℝ) * n = i.val := by
      rw [ang] at hz
      have hπ : (0 : ℝ) < 2 * π := by positivity
      field_simp at hz
      simpa using hz
    have hz0 : z = 0 := by
      have h1 : (z : ℝ) * n < n := by linarith
      have h2 : (0 : ℝ) ≤ z * n := by linarith
      have h3 : (z : ℝ) < 1 := by nlinarith
      have h4 : (0 : ℝ) ≤ z := by nlinarith
      have : z < 1 := by exact_mod_cast h3
      have : 0 ≤ z := by exact_mod_cast h4
      omega
    rw [hz0] at hz'
    simp only [Int.cast_zero, zero_mul] at hz'
    have : i.val = 0 := by exact_mod_cast hz'.symm
    rw [one_def, (ZMod.val_eq_zero i).1 this]
  · -- `sr i ↦ diag(1,−1) R(θ)` is never `1`
    have h00 := congrFun (congrFun h 0) 0
    have h11 := congrFun (congrFun h 1) 1
    change (reflM * rotM (ang n 1 i)) 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 at h00
    change (reflM * rotM (ang n 1 i)) 1 1 = (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 at h11
    simp [reflM, rotM, Matrix.mul_apply] at h00 h11
    linarith

/-- **Prop. `prop:Dn` (No aliasing), an unconditional instance**: `G = D₇`, `ρ = ρ₁`. -/
theorem noAliasing_D7 {S : Finset (DihedralGroup 7)} (hS : ∀ g x, x ∈ S → g⁻¹ * x * g ∈ S)
    (X₀ X Y : MatIdx → Matrix (Fin 2) (Fin 2) ℝ) (α β : ℝ) :
    gramBlock (rhoD 7 1) S X₀ α β X Y = gramBlock (rhoD 7 1) S X₀ 0 0 X Y :=
  noAliasing_Dn le_rfl (injective_rhoD_one 7) hS X₀ X Y α β

/-- **Prop. `prop:Dn` for `ρ₁` on every `D_n`, `n ≥ 7`**, with no faithfulness hypothesis. -/
theorem noAliasing_Dn_one {n : ℕ} [NeZero n] (hn : 7 ≤ n) {S : Finset (DihedralGroup n)}
    (hS : ∀ g x, x ∈ S → g⁻¹ * x * g ∈ S) (X₀ X Y : MatIdx → Matrix (Fin 2) (Fin 2) ℝ)
    (α β : ℝ) :
    gramBlock (rhoD n 1) S X₀ α β X Y = gramBlock (rhoD n 1) S X₀ 0 0 X Y :=
  noAliasing_Dn hn (injective_rhoD_one n) hS X₀ X Y α β

end GenExt

end O56

end MAIS05
