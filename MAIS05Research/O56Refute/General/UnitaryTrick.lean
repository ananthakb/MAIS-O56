module

public import MAIS05Research.O56Refute.Templates

/-!
# Weyl's unitary trick, and `lem:templates`(c) for every representation affording `χ`

Paper `o56.tex`, §3.1 ("Characters and Schur orthogonality"): "A (complex, finite-dimensional)
representation is a homomorphism `ρ : G → GL(V)`; after a choice of invariant inner product we may
assume `ρ(g)` unitary." Lemma `lem:templates`(c) is then stated for this unitary `ρ`.

`templates_c` (`O56Refute/Templates.lean`) takes the unitary matrix representation `ρ` as an
explicit argument. This file supplies the missing step and removes that argument:

* `avgGram ρ = Σ_g ρ(g)ᴴ ρ(g)` is positive definite (`avgGram_posDef`) and `ρ`-invariant
  (`conjTranspose_mul_avgGram_mul`); so `⟪x, y⟫_M = xᴴ M y` is an invariant Hermitian inner product
  (`exists_invariant_posDef`).
* **Weyl's unitary trick** `exists_conj_unitary`: for every matrix representation
  `ρ : G →* M_d(ℂ)` of a finite group there is an invertible `P` with `P ρ(g) P⁻¹` unitary for all
  `g`. `conjBy P ρ` is the conjugated representation; it has the same character
  (`trace_conjBy`) and the same isotypic subspace `V_{[ρ]}` (`isotypicSubspace_conjBy`).
* `exists_matrixRep_of_fdRep`, `exists_matrixRep_of_mem_irrChar`: every `χ ∈ IrrChar G` (the
  character of a simple object of `FDRep ℂ G`) is the character `tr ∘ ρ` of a matrix
  representation `ρ : G →* M_d(ℂ)`, `d = dim V`.
* `templates_c_of_rep`: `lem:templates`(c) for any matrix representation `ρ` affording `χ` (no
  unitarity assumed): with `σ = P ρ P⁻¹` unitary, `Λ_χ(u,v,w) = tr(û(σ̄) v̂(σ̄) ŵ(σ̄)*)`, and
  `Λ_χ` depends only on the components of `u, v, w` in `V_{[ρ]} = V_{[σ]}`.
* `templates_c_irr`: `lem:templates`(c) in the paper's form: for `χ` a nontrivial irreducible
  character there is a unitary representation `ρ` with `χ = χ_ρ`, and for it both the trace
  formula and the "in particular" clause hold.

The trace formula of (c) is stated for the unitary representation `σ` (for a non-unitary `ρ`,
`ŵ(ρ̄)*` is not a conjugation invariant and the formula is false in general); this is exactly the
paper's convention "after a choice of invariant inner product we may assume `ρ(g)` unitary".
Neither irreducibility nor nontriviality of `χ` is used by the proofs.
-/

@[expose] public noncomputable section

open Finset Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

variable {G : Type} [Group G] [Fintype G] {d : ℕ}

/-! ## An invariant Hermitian inner product -/

/-- The averaged Gram matrix `M = Σ_g ρ(g)ᴴ ρ(g)`; `⟪x, y⟫_M = xᴴ M y` is the invariant inner
product of §3.1. -/
def avgGram (ρ : G →* Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ g, (ρ g)ᴴ * ρ g

/-- `M = Σ_g ρ(g)ᴴ ρ(g)` is positive definite (the term `g = e` is `1`). Used for Weyl's unitary
trick (§3.1, before `lem:templates`). -/
lemma avgGram_posDef (ρ : G →* Matrix (Fin d) (Fin d) ℂ) : (avgGram ρ).PosDef := by
  classical
  have e : avgGram ρ = 1 + ∑ g ∈ univ.erase 1, (ρ g)ᴴ * ρ g := by
    rw [avgGram, ← Finset.add_sum_erase _ _ (mem_univ 1)]
    simp [map_one]
  rw [e]
  exact PosDef.one.add_posSemidef
    (posSemidef_sum _ fun g _ ↦ posSemidef_conjTranspose_mul_self _)

/-- Invariance `ρ(h)ᴴ M ρ(h) = M`. Used for Weyl's unitary trick (§3.1, before
`lem:templates`). -/
lemma conjTranspose_mul_avgGram_mul (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (h : G) :
    (ρ h)ᴴ * avgGram ρ * ρ h = avgGram ρ := by
  rw [avgGram, Matrix.mul_sum, Matrix.sum_mul]
  have e : ∀ g, (ρ h)ᴴ * ((ρ g)ᴴ * ρ g) * ρ h = (ρ (g * h))ᴴ * ρ (g * h) := by
    intro g
    rw [map_mul, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  simp_rw [e]
  exact Equiv.sum_comp (Equiv.mulRight h) (fun g ↦ (ρ g)ᴴ * ρ g)

/-- **Invariant inner product** (§3.1, "after a choice of invariant inner product"): every matrix
representation of a finite group preserves a positive definite Hermitian form `M`. -/
theorem exists_invariant_posDef (ρ : G →* Matrix (Fin d) (Fin d) ℂ) :
    ∃ M : Matrix (Fin d) (Fin d) ℂ, M.PosDef ∧ ∀ g, (ρ g)ᴴ * M * ρ g = M :=
  ⟨avgGram ρ, avgGram_posDef ρ, conjTranspose_mul_avgGram_mul ρ⟩

/-! ## Weyl's unitary trick -/

/-- The conjugated representation `g ↦ P ρ(g) P⁻¹` for an invertible `P`. -/
def conjBy (P : Matrix (Fin d) (Fin d) ℂ) (hP : IsUnit P) (ρ : G →* Matrix (Fin d) (Fin d) ℂ) :
    G →* Matrix (Fin d) (Fin d) ℂ where
  toFun g := P * ρ g * P⁻¹
  map_one' := by
    rw [map_one, Matrix.mul_one, mul_nonsing_inv _ ((isUnit_iff_isUnit_det P).1 hP)]
  map_mul' g h := by
    have hPd := (isUnit_iff_isUnit_det P).1 hP
    rw [map_mul]
    calc P * (ρ g * ρ h) * P⁻¹ = P * ρ g * (P⁻¹ * P) * ρ h * P⁻¹ := by
          rw [nonsing_inv_mul _ hPd]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = P * ρ g * P⁻¹ * (P * ρ h * P⁻¹) := by simp only [Matrix.mul_assoc]

/-- Unfolding `conjBy`. (Used for Weyl's unitary trick, §3.1, before `lem:templates`.) -/
lemma conjBy_apply (P : Matrix (Fin d) (Fin d) ℂ) (hP : IsUnit P)
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (g : G) : conjBy P hP ρ g = P * ρ g * P⁻¹ := rfl

/-- Conjugation preserves the character: `tr(P ρ(g) P⁻¹) = tr ρ(g)`. (Used for `lem:templates`(c),
§3.1.) -/
lemma trace_conjBy (P : Matrix (Fin d) (Fin d) ℂ) (hP : IsUnit P)
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (g : G) : (conjBy P hP ρ g).trace = (ρ g).trace := by
  rw [conjBy_apply, trace_mul_comm, ← Matrix.mul_assoc,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det P).1 hP), Matrix.one_mul]

/-- **Weyl's unitary trick** (§3.1, "after a choice of invariant inner product we may assume
`ρ(g)` unitary"). For every matrix representation `ρ : G →* M_d(ℂ)` of a finite group there is an
invertible `P` such that `P ρ(g) P⁻¹` is unitary for every `g`. -/
theorem exists_conj_unitary (ρ : G →* Matrix (Fin d) (Fin d) ℂ) :
    ∃ P : Matrix (Fin d) (Fin d) ℂ, ∃ hP : IsUnit P,
      ∀ g, conjBy P hP ρ g ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  obtain ⟨P, hP, hM⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp (avgGram_posDef ρ).isStrictlyPositive
  refine ⟨P, hP, fun g ↦ ?_⟩
  have hPd := (isUnit_iff_isUnit_det P).1 hP
  have hPHd : IsUnit Pᴴ.det := by rw [det_conjTranspose]; exact hPd.star
  rw [star_eq_conjTranspose] at hM
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, conjBy_apply, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_nonsing_inv]
  have hinv := conjTranspose_mul_avgGram_mul ρ g
  calc (Pᴴ)⁻¹ * ((ρ g)ᴴ * Pᴴ) * (P * ρ g * P⁻¹)
      = (Pᴴ)⁻¹ * ((ρ g)ᴴ * (Pᴴ * P) * ρ g) * P⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (Pᴴ)⁻¹ * Pᴴ * (P * P⁻¹) := by rw [← hM, hinv, hM]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [nonsing_inv_mul _ hPHd, mul_nonsing_inv _ hPd, Matrix.one_mul]

/-! ## The isotypic subspace is a conjugation invariant -/

/-- If `σ(g) = A ρ(g) B` for fixed matrices `A, B`, then `V_{[σ]} ⊆ V_{[ρ]}`: the real and imaginary
parts of the matrix coefficients of `σ` are real combinations of those of `ρ`. (Used for
`lem:templates`(c), §3.1.) -/
lemma isotypicSubspace_le_of_eq_mul (ρ σ : G →* Matrix (Fin d) (Fin d) ℂ)
    (A B : Matrix (Fin d) (Fin d) ℂ) (h : ∀ g, σ g = A * ρ g * B) :
    isotypicSubspace σ ≤ isotypicSubspace ρ := by
  set re : Fin d × Fin d → EuclideanSpace ℝ G := fun kl ↦ WithLp.toLp 2 fun g ↦ (ρ g kl.1 kl.2).re
  set im : Fin d × Fin d → EuclideanSpace ℝ G := fun kl ↦ WithLp.toLp 2 fun g ↦ (ρ g kl.1 kl.2).im
  have hre : ∀ kl, re kl ∈ isotypicSubspace ρ := fun kl ↦
    Submodule.subset_span (Or.inl ⟨kl, rfl⟩)
  have him : ∀ kl, im kl ∈ isotypicSubspace ρ := fun kl ↦
    Submodule.subset_span (Or.inr ⟨kl, rfl⟩)
  have hentry : ∀ i j g, σ g i j = ∑ k, ∑ l, (A i k * B l j) * ρ g k l := by
    intro i j g
    rw [h, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  refine Submodule.span_le.2 ?_
  rintro _ (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
  · have e : (WithLp.toLp 2 fun g ↦ (σ g i j).re : EuclideanSpace ℝ G)
        = ∑ k, ∑ l, ((A i k * B l j).re • re (k, l) - (A i k * B l j).im • im (k, l)) := by
      ext g
      simp only [hentry, Complex.re_sum, Complex.mul_re, re, im,
        WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
    change (WithLp.toLp 2 fun g ↦ (σ g i j).re : EuclideanSpace ℝ G) ∈ _
    rw [e]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.sum_mem _ fun l _ ↦
      Submodule.sub_mem _ (Submodule.smul_mem _ _ (hre _)) (Submodule.smul_mem _ _ (him _))
  · have e : (WithLp.toLp 2 fun g ↦ (σ g i j).im : EuclideanSpace ℝ G)
        = ∑ k, ∑ l, ((A i k * B l j).re • im (k, l) + (A i k * B l j).im • re (k, l)) := by
      ext g
      simp only [hentry, Complex.im_sum, Complex.mul_im, re, im,
        WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
    change (WithLp.toLp 2 fun g ↦ (σ g i j).im : EuclideanSpace ℝ G) ∈ _
    rw [e]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.sum_mem _ fun l _ ↦
      Submodule.add_mem _ (Submodule.smul_mem _ _ (him _)) (Submodule.smul_mem _ _ (hre _))

/-- Conjugate representations have the same isotypic subspace: `V_{[PρP⁻¹]} = V_{[ρ]}` (so
`V_{[ρ]}` of §3.1 does not depend on the choice of invariant inner product). -/
theorem isotypicSubspace_conjBy (P : Matrix (Fin d) (Fin d) ℂ) (hP : IsUnit P)
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) :
    isotypicSubspace (conjBy P hP ρ) = isotypicSubspace ρ := by
  have hPd := (isUnit_iff_isUnit_det P).1 hP
  refine le_antisymm (isotypicSubspace_le_of_eq_mul _ _ P P⁻¹ fun g ↦ rfl)
    (isotypicSubspace_le_of_eq_mul _ _ P⁻¹ P fun g ↦ ?_)
  rw [conjBy_apply]
  calc ρ g = (P⁻¹ * P) * ρ g * (P⁻¹ * P) := by
        rw [nonsing_inv_mul _ hPd, Matrix.one_mul, Matrix.mul_one]
    _ = P⁻¹ * (P * ρ g * P⁻¹) * P := by simp only [Matrix.mul_assoc]

/-! ## `lem:templates`(c) for every representation affording `χ` -/

/-- **`lem:templates`(c) ("Templates", Lemma 3.1(c)), for any matrix representation affording
`χ`.** Let `ρ : G →* M_d(ℂ)` be any matrix representation with character `χ = tr ∘ ρ` (not assumed
unitary). Then there are an invertible `P` and the unitary representation `σ = P ρ P⁻¹` (Weyl's
unitary trick), with the same character `χ` and the same isotypic subspace `V_{[σ]} = V_{[ρ]}`,
such that for all `u, v, w ∈ ℝ^G`
* `Λ_χ(u,v,w) = tr(û(σ̄) v̂(σ̄) ŵ(σ̄)*)`, and
* `Λ_χ(u,v,w) = Λ_χ(Πu, Πv, Πw)` with `Π` the orthogonal projection onto `V_{[ρ]}` ("`Λ_χ` depends
  only on the components of `u, v, w` in `V_{[ρ]}`"). -/
theorem templates_c_of_rep (ρ : G →* Matrix (Fin d) (Fin d) ℂ) {χ : G → ℂ}
    (hχ : ∀ g, χ g = (ρ g).trace) :
    ∃ P : Matrix (Fin d) (Fin d) ℂ, ∃ hP : IsUnit P,
      (∀ g, conjBy P hP ρ g ∈ Matrix.unitaryGroup (Fin d) ℂ) ∧
      (∀ g, χ g = (conjBy P hP ρ g).trace) ∧
      isotypicSubspace (conjBy P hP ρ) = isotypicSubspace ρ ∧
      (∀ u v w : G → ℝ, templateForm χ u v w
        = (fourierHat u (conjRep (conjBy P hP ρ)) * fourierHat v (conjRep (conjBy P hP ρ))
            * (fourierHat w (conjRep (conjBy P hP ρ)))ᴴ).trace) ∧
      (∀ u v w : EuclideanSpace ℝ G, templateForm χ u v w
        = templateForm χ ((isotypicSubspace ρ).starProjection u)
            ((isotypicSubspace ρ).starProjection v) ((isotypicSubspace ρ).starProjection w)) := by
  obtain ⟨P, hP, hU⟩ := exists_conj_unitary ρ
  have hχ' : ∀ g, χ g = (conjBy P hP ρ g).trace := fun g ↦ by rw [trace_conjBy, hχ]
  have hiso := isotypicSubspace_conjBy P hP ρ
  refine ⟨P, hP, hU, hχ', hiso, fun u v w ↦ templates_c _ hU hχ' u v w, fun u v w ↦ ?_⟩
  rw [← hiso]
  exact templates_c_projection _ hU hχ' u v w

/-! ## From `IrrChar` to a matrix representation -/

/-- Every finite-dimensional representation `V` (an object of `FDRep ℂ G`) is afforded by a matrix
representation `ρ : G →* M_d(ℂ)`, `d = dim V`: `χ_V = tr ∘ ρ` (§3.1; used for
`lem:templates`(c)). -/
theorem exists_matrixRep_of_fdRep (V : FDRep ℂ G) :
    ∃ d : ℕ, ∃ ρ : G →* Matrix (Fin d) (Fin d) ℂ, ∀ g, V.character g = (ρ g).trace := by
  let b := Module.finBasis ℂ V
  refine ⟨Module.finrank ℂ V,
    (LinearMap.toMatrixAlgEquiv b).toAlgHom.toRingHom.toMonoidHom.comp V.ρ, fun g ↦ ?_⟩
  rw [FDRep.character, LinearMap.trace_eq_matrix_trace ℂ b]
  rfl

/-- Every irreducible character `χ ∈ IrrChar G` is the character `tr ∘ ρ` of a matrix
representation `ρ : G →* M_d(ℂ)` (§3.1, `χ = χ_ρ`). -/
theorem exists_matrixRep_of_mem_irrChar {χ : G → ℂ} (hχ : χ ∈ IrrChar G) :
    ∃ d : ℕ, ∃ ρ : G →* Matrix (Fin d) (Fin d) ℂ, ∀ g, χ g = (ρ g).trace := by
  obtain ⟨V, -, rfl⟩ := hχ
  exact exists_matrixRep_of_fdRep V

/-- **`lem:templates`(c) ("Templates", Lemma 3.1(c)), in the paper's form.** Let `χ` be a
nontrivial irreducible character. Then `χ = χ_ρ` for a unitary representation
`ρ : G →* U(d)` (§3.1: "after a choice of invariant inner product we may assume `ρ(g)` unitary"),
and for all `u, v, w ∈ ℝ^G`:
`Λ_χ(u,v,w) = tr(û(ρ̄) v̂(ρ̄) ŵ(ρ̄)*)`; in particular `Λ_χ` depends only on the components of
`u, v, w` in `V_{[ρ]}` (`Λ_χ(u,v,w) = Λ_χ(Πu, Πv, Πw)`, `Π` the orthogonal projection onto
`V_{[ρ]}`). (Irreducibility and nontriviality are not used: `χ ∈ IrrChar G` is only used to get a
representation affording `χ`.) -/
theorem templates_c_irr {χ : G → ℂ} (hχ : χ ∈ NontrivIrrChar G) :
    ∃ d : ℕ, ∃ ρ : G →* Matrix (Fin d) (Fin d) ℂ,
      (∀ g, ρ g ∈ Matrix.unitaryGroup (Fin d) ℂ) ∧ (∀ g, χ g = (ρ g).trace) ∧
      (∀ u v w : G → ℝ, templateForm χ u v w
        = (fourierHat u (conjRep ρ) * fourierHat v (conjRep ρ)
            * (fourierHat w (conjRep ρ))ᴴ).trace) ∧
      (∀ u v w : EuclideanSpace ℝ G, templateForm χ u v w
        = templateForm χ ((isotypicSubspace ρ).starProjection u)
            ((isotypicSubspace ρ).starProjection v) ((isotypicSubspace ρ).starProjection w)) := by
  obtain ⟨d, ρ₀, hρ₀⟩ := exists_matrixRep_of_mem_irrChar hχ.1
  obtain ⟨P, hP, hU, hχ', hiso, hc, hproj⟩ := templates_c_of_rep ρ₀ hρ₀
  exact ⟨d, conjBy P hP ρ₀, hU, hχ', hc, by rw [hiso]; exact hproj⟩

end O56

end MAIS05
