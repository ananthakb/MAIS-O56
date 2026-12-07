module

public import MAIS05Research.O56Refute.General.S3Instance
public import MAIS05Research.O56Refute.General.Nuclear
public import MAIS05Research.O56Refute.Structure.Dihedral
public import MAIS05Research.O56Refute.Examples

/-!
# Beyond `S₃`: linking `General/Nuclear.lean` to the rest of `General/`

Paper: `paper/o56.tex`, §9 `def:brf` ("Balanced rank-one frame"), `def:config`,
`prop:nuclear` ("Nuclear decompositions"), and the recalled fact (R2).

`General/Nuclear.lean` was written with its own minimal structures. This file proves that they are
the same as the ones used by `General/{Rep,Frame,Config}.lean`, and instantiates `prop:nuclear` at a
genuine frame.

* Frames: `isBalancedRankOneFrame_iff` (`Nuclear.IsBalancedRankOneFrame p r` for `p r : Fin ℓ → ℝ^d`
  ↔ `BalancedRankOneFrame p r`), and `isOrthonormalFamily_iff` (the hidden bases).
* Representations: `OrthRep.toMatHom ρ : G →* M_d(ℝ)` with `ρ(g⁻¹) = ρ(g)ᵀ`
  (`OrthRep.toMatHom_inv`), and `OrthRep.ofMatHom` in the other direction (they are inverse,
  `toMatHom_ofMatHom`, `ofMatHom_toMatHom`); `schurOrthogonality_iff`:
  `Nuclear.SchurOrthogonality d (toMatHom ρ) ↔ SchurOrthogonal ρ`; `coordFun_toMatHom`:
  `Nuclear.coordFun = coef`.
* The three `S₃` homs `Nuclear.rhoHom`, `GenExt.rhoHom` (`Structure/Dihedral.lean`) and `O56.rhoHom`
  (`Examples.lean`) are all `toMatHom rhoS3` (`nuclear_rhoHom_eq`, `genExt_rhoHom_eq`,
  `examples_rhoHom_eq`).
* `prop_nuclear_pentagon`: `Nuclear.prop_nuclear` at the pentagon frame `pentagonFrame α β` with the
  hidden bases of the `S₃` family (`qfam`), i.e. at the configuration of `ex:S3config`;
  `prop_nuclear_lagrangian_S3` and `prop_nuclear_lagrangian_orthRep`: `prop_nuclear_lagrangian` at
  the standard representation of `S₃` and at any `OrthRep` satisfying `SchurOrthogonal`.
-/

@[expose] public noncomputable section

open Finset Matrix

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

namespace General

variable {G : Type} [Group G] [Fintype G] {d : ℕ}

/-! ## Frames -/

/-- `Σ_k p_k² = p·p`. (Used in the link for `prop:nuclear` ("Nuclear decompositions") and `def:brf`
("Balanced rank-one frame").) -/
lemma sum_sq_eq_dotProduct (p : Fin d → ℝ) : ∑ k, p k ^ 2 = p ⬝ᵥ p := by
  simp [dotProduct, sq]

/-- **`def:brf`** ("Balanced rank-one frame"): the structure `Nuclear.IsBalancedRankOneFrame` of
`General/Nuclear.lean` is the structure `BalancedRankOneFrame` of `General/Frame.lean`. -/
theorem isBalancedRankOneFrame_iff {ℓ : ℕ} (p r : Fin ℓ → Fin d → ℝ) :
    Nuclear.IsBalancedRankOneFrame p r ↔ BalancedRankOneFrame p r := by
  constructor
  · rintro ⟨hp, hr, hb, ht⟩
    refine ⟨fun j ↦ by rw [sum_sq_eq_dotProduct]; exact hp j,
      fun j ↦ by rw [sum_sq_eq_dotProduct]; exact hr j, hb, fun X ↦ ?_⟩
    rw [Fintype.card_fin]; exact ht X
  · rintro ⟨hp, hr, hb, ht⟩
    refine ⟨fun j ↦ by rw [← sum_sq_eq_dotProduct]; exact hp j,
      fun j ↦ by rw [← sum_sq_eq_dotProduct]; exact hr j, hb, fun X ↦ ?_⟩
    have := ht X; rw [Fintype.card_fin] at this; exact this

/-- **`def:config`** ("The configuration θ(𝓕)"): the hidden bases of `General/Nuclear.lean`
(`Nuclear.IsOrthonormalFamily`) are those of `General/Config.lean`. -/
theorem isOrthonormalFamily_iff {ι : Type*} (q : ι → Fin d → Fin d → ℝ) :
    (∀ j, Nuclear.IsOrthonormalFamily (q j))
      ↔ ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0 := Iff.rfl

/-! ## Representations -/

/-- An orthogonal representation as a hom into `M_d(ℝ)` (the shape used in
`General/Nuclear.lean`). -/
def OrthRep.toMatHom (ρ : OrthRep G d) : G →* Nuclear.Mat d :=
  (Matrix.orthogonalGroup (Fin d) ℝ).subtype.comp ρ

@[simp] lemma OrthRep.toMatHom_apply (ρ : OrthRep G d) (g : G) : ρ.toMatHom g = mat ρ g := rfl

/-- (R2) setting of `prop:nuclear`: `ρ(g⁻¹) = ρ(g)ᵀ` for `toMatHom ρ`. -/
lemma OrthRep.toMatHom_inv (ρ : OrthRep G d) (g : G) : ρ.toMatHom g⁻¹ = (ρ.toMatHom g)ᵀ :=
  mat_inv ρ g

/-- A hom `G →* M_d(ℝ)` with `ρ(g⁻¹) = ρ(g)ᵀ` as an `OrthRep`. -/
def OrthRep.ofMatHom (ρ : G →* Nuclear.Mat d) (hρ : ∀ g, ρ g⁻¹ = (ρ g)ᵀ) : OrthRep G d where
  toFun g := ⟨ρ g, (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).2 (by
    rw [← hρ, ← map_mul, mul_inv_cancel, map_one])⟩
  map_one' := Subtype.ext (map_one ρ)
  map_mul' g h := Subtype.ext (map_mul ρ g h)

/-- `toMatHom ∘ ofMatHom = id`. (Used in the link for `prop:nuclear` ("Nuclear decompositions") and
`def:brf` ("Balanced rank-one frame").) -/
lemma OrthRep.toMatHom_ofMatHom (ρ : G →* Nuclear.Mat d) (hρ : ∀ g, ρ g⁻¹ = (ρ g)ᵀ) :
    (OrthRep.ofMatHom ρ hρ).toMatHom = ρ := MonoidHom.ext fun _ ↦ rfl

/-- `ofMatHom ∘ toMatHom = id`. (Used in the link for `prop:nuclear` ("Nuclear decompositions") and
`def:brf` ("Balanced rank-one frame").) -/
lemma OrthRep.ofMatHom_toMatHom (ρ : OrthRep G d) :
    OrthRep.ofMatHom ρ.toMatHom ρ.toMatHom_inv = ρ := MonoidHom.ext fun _ ↦ rfl

/-- **(R2)** (Schur orthogonality, recalled in the paper): the hypothesis
`Nuclear.SchurOrthogonality` of `General/Nuclear.lean` is the hypothesis `SchurOrthogonal` of
`General/Rep.lean`. -/
theorem schurOrthogonality_iff (ρ : OrthRep G d) :
    Nuclear.SchurOrthogonality d ρ.toMatHom ↔ SchurOrthogonal ρ := by
  constructor
  · intro h
    refine ⟨fun i j k l ↦ ?_⟩
    rw [show (∑ g, mat ρ g i j * mat ρ g k l) = ∑ g, ρ.toMatHom g i j * ρ.toMatHom g k l from rfl,
      h i j k l]
    by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl]
  · intro h i j k l
    rw [show (∑ g, ρ.toMatHom g i j * ρ.toMatHom g k l) = ∑ g, mat ρ g i j * mat ρ g k l from rfl,
      h.sum_mul i j k l]
    by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl]

/-- `Nuclear.coordFun (toMatHom ρ) X = u_X = coef ρ X` (eq. `eq:Tmatrix` setting). -/
lemma coordFun_toMatHom (ρ : OrthRep G d) (X : Nuclear.Mat d) :
    Nuclear.coordFun ρ.toMatHom X = coef ρ X := rfl

/-! ## The three `S₃` homs -/

/-- `Nuclear.rhoHom` is the standard representation `rhoS3`. -/
lemma nuclear_rhoHom_eq : Nuclear.rhoHom = rhoS3.toMatHom := MonoidHom.ext fun _ ↦ rfl

/-- `GenExt.rhoHom` (`Structure/Dihedral.lean`) is the standard representation `rhoS3`. -/
lemma genExt_rhoHom_eq : GenExt.rhoHom = rhoS3.toMatHom := MonoidHom.ext fun _ ↦ rfl

/-- `O56.rhoHom` (`Examples.lean`) is the standard representation `rhoS3`. -/
lemma examples_rhoHom_eq : O56.rhoHom = rhoS3.toMatHom := MonoidHom.ext fun _ ↦ rfl

/-! ## `prop:nuclear` at the pentagon frame and at `S₃` -/

/-- **`prop:nuclear`** ("Nuclear decompositions") at the `S₃` instance (`ex:S3config`): the pentagon
frame `p_j = e(α + jπ/5)`, `r_j = e(β + 3jπ/5)` (`lem:brf`(c)) with the hidden bases
`q_{j,s} = e(t_j + sπ/2)` of the `S₃` family (`qfam`), `ℓ = 5`, `d = 2`. -/
theorem prop_nuclear_pentagon (p : EuclideanSpace ℝ (Fin 7)) :
    (∑ j, ∑ s, Nuclear.rankOne (vecMulVec (pvec (p 0) j) (qfam p j s))
        (vecMulVec (qfam p j s) (rvec (p 1) j)) (vecMulVec (pvec (p 0) j) (rvec (p 1) j))
        = (((5 : ℕ) : ℝ) / (2 : ℕ) ^ 2) • Nuclear.matMul 2) ∧
    Fintype.card (Fin 5 × Fin 2) = 5 * 2 ∧
    Nuclear.IsNuclearDecomp (Nuclear.matMul 2) (fun _ : Fin 5 × Fin 2 ↦ ((2 : ℕ) : ℝ) ^ 2 / (5 : ℕ))
        (fun t ↦ vecMulVec (pvec (p 0) t.1) (qfam p t.1 t.2))
        (fun t ↦ vecMulVec (qfam p t.1 t.2) (rvec (p 1) t.1))
        (fun t ↦ vecMulVec (pvec (p 0) t.1) (rvec (p 1) t.1)) ∧
    ∑ _t : Fin 5 × Fin 2, |((2 : ℕ) : ℝ) ^ 2 / (5 : ℕ)| = ((2 : ℕ) : ℝ) ^ 3 ∧
    Nuclear.nuclearNorm (Nuclear.matMul 2) = ((2 : ℕ) : ℝ) ^ 3 ∧
    Nuclear.IsDualCertificate (Nuclear.matMul 2) (Nuclear.matMul 2) ∧
    (∀ X Y Z : Nuclear.Mat 2, Nuclear.IsUnitF X → Nuclear.IsUnitF Y → Nuclear.IsUnitF Z →
      (Nuclear.tpair (Nuclear.matMul 2) (Nuclear.rankOne X Y Z) = 1 ↔
        (X, Y, Z) ∈ Nuclear.normingSet 2)) ∧
    (∀ (j : Fin 5) (s : Fin 2) (κ : ℝ), κ ≠ 0 →
      Nuclear.dangerAt (κ • Nuclear.normingMap (pvec (p 0) j) (qfam p j s) (rvec (p 1) j))
        = {D | ∃ (c : ℝ) (T : Nuclear.Mat 2 × Nuclear.Mat 2 × Nuclear.Mat 2),
            T ∈ Nuclear.normingTangent (pvec (p 0) j) (qfam p j s) (rvec (p 1) j) ∧
            D = c • Nuclear.normingMap (pvec (p 0) j) (qfam p j s) (rvec (p 1) j) + T}) :=
  Nuclear.prop_nuclear ((isBalancedRankOneFrame_iff _ _).2 (pentagonFrame (p 0) (p 1)))
    ((isOrthonormalFamily_iff _).2 (hq_fam p)) (by norm_num)

/-- **`prop:nuclear`** ("Nuclear decompositions"), the Lagrangian sentence, at the standard
representation of `S₃` (R2 verified, `schur_rhoS3`). -/
theorem prop_nuclear_lagrangian_S3 (μ₀ cχ : ℝ) :
    (∀ X Y Z : Nuclear.Mat 2,
      2 * μ₀ * cχ * Nuclear.charLambda rhoS3.toMatHom (Nuclear.coordFun rhoS3.toMatHom X)
          (Nuclear.coordFun rhoS3.toMatHom Y) (Nuclear.coordFun rhoS3.toMatHom Z)
        = (2 * μ₀ * cχ * ((Fintype.card S3 : ℝ) / (2 : ℕ)) ^ 3)
            * Nuclear.tpair (Nuclear.matMul 2) (Nuclear.rankOne X Y Z)) ∧
    Nuclear.IsDualCertificate (Nuclear.matMul 2) (Nuclear.matMul 2) ∧
    (∀ κ : ℝ, μ₀ * (cχ * ((Fintype.card S3 : ℝ) / (2 : ℕ)) ^ 2 * κ) = 1 →
      2 * μ₀ * cχ * ((Fintype.card S3 : ℝ) / (2 : ℕ)) ^ 3
        = 2 * ((Fintype.card S3 : ℝ) / (2 : ℕ)) / κ) :=
  Nuclear.prop_nuclear_lagrangian rhoS3.toMatHom_inv
    ((schurOrthogonality_iff rhoS3).2 schur_rhoS3) μ₀ cχ

/-- **`prop:nuclear`** ("Nuclear decompositions"), the Lagrangian sentence, for any `OrthRep`
satisfying `SchurOrthogonal` (the hypothesis used by `thm:config` in `General/Config.lean`). -/
theorem prop_nuclear_lagrangian_orthRep (ρ : OrthRep G d) (hS : SchurOrthogonal ρ) (μ₀ cχ : ℝ) :
    (∀ X Y Z : Nuclear.Mat d,
      2 * μ₀ * cχ * Nuclear.charLambda ρ.toMatHom (coef ρ X) (coef ρ Y) (coef ρ Z)
        = (2 * μ₀ * cχ * ((Fintype.card G : ℝ) / d) ^ 3)
            * Nuclear.tpair (Nuclear.matMul d) (Nuclear.rankOne X Y Z)) ∧
    Nuclear.IsDualCertificate (Nuclear.matMul d) (Nuclear.matMul d) ∧
    (∀ κ : ℝ, μ₀ * (cχ * ((Fintype.card G : ℝ) / d) ^ 2 * κ) = 1 →
      2 * μ₀ * cχ * ((Fintype.card G : ℝ) / d) ^ 3 = 2 * ((Fintype.card G : ℝ) / d) / κ) :=
  Nuclear.prop_nuclear_lagrangian ρ.toMatHom_inv ((schurOrthogonality_iff ρ).2 hS) μ₀ cχ

end General

end O56

end MAIS05
