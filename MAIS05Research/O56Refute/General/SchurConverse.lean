module

public import MAIS05Research.O56Refute.General.CharBridge

/-!
# Absolutely irreducible orthogonal representations satisfy Schur orthogonality

Paper `o56.tex`, §3.1 ("Real, complex and quaternionic type"; fact (R2)) and §9 ("Single-irrep
configurations"): `ρ : G → O(d)` is "irreducible of real type". The development encodes this by
the hypothesis `SchurOrthogonal ρ` (`General/Rep.lean`), the orthogonality relations (R2)
`Σ_g ρ(g)_{ij} ρ(g)_{kl} = (n/d) δ_{ik} δ_{jl}` for the real matrix coefficients, and
`General/CharBridge.lean` proves one direction, `SchurOrthogonal ρ → chiC ρ ∈ IrrChar G`.

This file proves the converse and hence the equivalence, for every `d ≥ 1`:

* `avgConj ρ A = Σ_g ρ(g) A ρ(g)ᵀ` commutes with every `ρ(h)` (`mat_mul_avgConj`);
* `avgConjC_intertwining`: its complexification is an intertwining map of the complexification
  `rhoC ρ` (on `ℂ^d`, `General/CharBridge.lean`);
* Schur's lemma, in Mathlib's form `Representation.card_inv_mul_sum_char_mul_char_eq_finrank`
  (`(1/n) Σ_g χ(g) χ(g⁻¹) = dim Hom_G(ρ_ℂ, ρ_ℂ)`) together with
  `FDRep.simple_iff_char_is_norm_one`: if `rhoFD ρ` is simple, every intertwining map is a scalar,
  so `avgConj ρ A = (n/d) tr(A) · 1` (`avgConj_eq_of_simple`);
* `schurOrthogonal_of_simple`: taking `A = E_{jl}` gives (R2);
* `schurOrthogonal_iff_simple`: `SchurOrthogonal ρ ↔ Simple (rhoFD ρ)` (the complexification is a
  simple object of `FDRep ℂ G`, i.e. `ρ` is absolutely irreducible);
* `schurOrthogonal_iff_mem_irrChar`: `SchurOrthogonal ρ ↔ chiC ρ ∈ IrrChar G`.

So, for an orthogonal representation, `SchurOrthogonal` is exactly "irreducible of real type"
(absolutely irreducible: the complexification is irreducible), as the docstring of
`SchurOrthogonal` asserts.
-/

@[expose] public noncomputable section

open Finset CategoryTheory

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

namespace General

variable {G : Type} [Group G] [Fintype G] {d : ℕ}

/-- The averaged conjugate `Σ_g ρ(g) A ρ(g)ᵀ` of a real matrix `A`. -/
def avgConj (ρ : OrthRep G d) (A : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ g, mat ρ g * A * (mat ρ g).transpose

/-- `ρ(h) C ρ(h)ᵀ = C` for `C = Σ_g ρ(g) A ρ(g)ᵀ`. (Used to derive (R2), §3.1, from absolute
irreducibility.) -/
lemma conj_avgConj (ρ : OrthRep G d) (A : Matrix (Fin d) (Fin d) ℝ) (h : G) :
    mat ρ h * avgConj ρ A * (mat ρ h).transpose = avgConj ρ A := by
  rw [avgConj, Matrix.mul_sum, Matrix.sum_mul]
  have e : ∀ g, mat ρ h * (mat ρ g * A * (mat ρ g).transpose) * (mat ρ h).transpose
      = mat ρ (h * g) * A * (mat ρ (h * g)).transpose := by
    intro g
    rw [mat_mul, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  simp_rw [e]
  exact Equiv.sum_comp (Equiv.mulLeft h) (fun g ↦ mat ρ g * A * (mat ρ g).transpose)

/-- `C = Σ_g ρ(g) A ρ(g)ᵀ` commutes with every `ρ(h)`. (Used to derive (R2), §3.1, from absolute
irreducibility.) -/
lemma mat_mul_avgConj (ρ : OrthRep G d) (A : Matrix (Fin d) (Fin d) ℝ) (h : G) :
    mat ρ h * avgConj ρ A = avgConj ρ A * mat ρ h := by
  calc mat ρ h * avgConj ρ A
      = mat ρ h * avgConj ρ A * ((mat ρ h).transpose * mat ρ h) := by
        rw [mat_transpose_mul, Matrix.mul_one]
    _ = (mat ρ h * avgConj ρ A * (mat ρ h).transpose) * mat ρ h := by
        simp only [Matrix.mul_assoc]
    _ = avgConj ρ A * mat ρ h := by rw [conj_avgConj]

/-- `tr(Σ_g ρ(g) A ρ(g)ᵀ) = n tr A`. (Used to derive (R2), §3.1, from absolute
irreducibility.) -/
lemma trace_avgConj (ρ : OrthRep G d) (A : Matrix (Fin d) (Fin d) ℝ) :
    (avgConj ρ A).trace = (Fintype.card G : ℝ) * A.trace := by
  rw [avgConj, Matrix.trace_sum]
  have e : ∀ g, (mat ρ g * A * (mat ρ g).transpose).trace = A.trace := by
    intro g
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, mat_transpose_mul, Matrix.one_mul]
  simp [e]

/-- The complexified matrix of a real matrix. -/
abbrev cplx (C : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  C.map (fun x : ℝ ↦ (x : ℂ))

/-- Complexification is multiplicative. (Used to derive (R2), §3.1, from absolute
irreducibility.) -/
lemma cplx_mul (C D : Matrix (Fin d) (Fin d) ℝ) : cplx (C * D) = cplx C * cplx D := by
  ext i j
  simp [cplx, Matrix.mul_apply]

/-- The complexification of `Σ_g ρ(g) A ρ(g)ᵀ` intertwines the complexification `rhoC ρ` with
itself. -/
def avgConjC (ρ : OrthRep G d) (A : Matrix (Fin d) (Fin d) ℝ) :
    Representation.IntertwiningMap (rhoC ρ) (rhoC ρ) :=
  LinearMap.intertwiningMap_of_isIntertwiningMap (rhoC ρ) (rhoC ρ)
    (cplx (avgConj ρ A)).mulVecLin fun g v ↦ by
      change (cplx (avgConj ρ A)).mulVecLin ((rhoMatC ρ g).mulVecLin v)
        = (rhoMatC ρ g).mulVecLin ((cplx (avgConj ρ A)).mulVecLin v)
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, rhoMatC_apply]
      rw [← cplx_mul, ← cplx_mul, ← mat_mul_avgConj]

/-- **Schur's lemma for `ρ_ℂ`.** If the complexification `rhoFD ρ` is simple, the space of
intertwining maps `ρ_ℂ → ρ_ℂ` has dimension `1`. (Used to derive (R2), §3.1, from absolute
irreducibility.) -/
lemma finrank_intertwining_of_simple (ρ : OrthRep G d) [Simple (rhoFD ρ)] :
    Module.finrank ℂ (Representation.IntertwiningMap (rhoC ρ) (rhoC ρ)) = 1 := by
  have hn : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := G)).ne'
  have : NeZero (Nat.card G : ℂ) := ⟨hn⟩
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hn
  have h1 := (FDRep.simple_iff_char_is_norm_one (rhoFD ρ)).1 inferInstance
  have hch : ∀ g, (rhoFD ρ).character g = (rhoC ρ).character g := fun g ↦ by
    rw [FDRep.character, rhoFD, FDRep.of_ρ']; rfl
  simp only [hch] at h1
  have h2 := Representation.card_inv_mul_sum_char_mul_char_eq_finrank (rhoC ρ) (rhoC ρ)
  rw [h1, inv_mul_cancel₀ hn] at h2
  exact_mod_cast h2.symm

/-- If the complexification of `ρ` is simple, then `Σ_g ρ(g) A ρ(g)ᵀ = (n/d) tr(A) · 1` for every
real matrix `A` (the averaging argument of (R2), §3.1). -/
theorem avgConj_eq_of_simple (ρ : OrthRep G d) [Simple (rhoFD ρ)] (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    avgConj ρ A = ((Fintype.card G : ℝ) / d * A.trace) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hid : Representation.IntertwiningMap.id (rhoC ρ) ≠ 0 := by
    intro h
    have := congrArg (fun f : Representation.IntertwiningMap (rhoC ρ) (rhoC ρ) ↦
      f (Pi.single ⟨0, hd⟩ 1)) h
    simp at this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hid).1
    (finrank_intertwining_of_simple ρ) (avgConjC ρ A)
  -- entries of the complexified average
  have hentry : ∀ i k, ((avgConj ρ A i k : ℝ) : ℂ) = if i = k then c else 0 := by
    intro i k
    have := congrArg (fun f : Representation.IntertwiningMap (rhoC ρ) (rhoC ρ) ↦
      f (Pi.single k 1) i) hc
    simp only [avgConjC, LinearMap.intertwiningMap_of_isIntertwiningMap] at this
    change (c • (Pi.single k 1 : Fin d → ℂ)) i
      = ((cplx (avgConj ρ A)).mulVec (Pi.single k 1)) i at this
    rw [Matrix.mulVec_single_one] at this
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Matrix.col_apply, Matrix.map_apply] at this
    rw [← this]
  have hreal : ∀ i k, avgConj ρ A i k = if i = k then c.re else 0 := by
    intro i k
    have := congrArg Complex.re (hentry i k)
    simp only [Complex.ofReal_re] at this
    rw [this]; split_ifs <;> simp
  have htr := trace_avgConj ρ A
  have htr' : (avgConj ρ A).trace = d * c.re := by
    simp [Matrix.trace, hreal]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hc : c.re = (Fintype.card G : ℝ) / d * A.trace := by
    field_simp
    linarith
  ext i k
  rw [hreal, Matrix.smul_apply, Matrix.one_apply, hc]
  split_ifs <;> simp

/-- **Absolute irreducibility implies Schur orthogonality (R2).** If `ρ : G → O(d)` (`d ≥ 1`) has
simple complexification (`rhoFD ρ` is a simple object of `FDRep ℂ G`: `ρ` is irreducible of real
type), then `Σ_g ρ(g)_{ij} ρ(g)_{kl} = (n/d) δ_{ik} δ_{jl}`, i.e. `SchurOrthogonal ρ`. Proof:
average `E_{jl}` over `G` and apply Schur's lemma (`avgConj_eq_of_simple`). -/
theorem schurOrthogonal_of_simple (ρ : OrthRep G d) [Simple (rhoFD ρ)] (hd : 0 < d) :
    SchurOrthogonal ρ := by
  refine ⟨fun i j k l ↦ ?_⟩
  have h := congrFun (congrFun (avgConj_eq_of_simple ρ hd (Matrix.single j l 1)) i) k
  have lhs : avgConj ρ (Matrix.single j l 1) i k = ∑ g, mat ρ g i j * mat ρ g k l := by
    simp only [avgConj, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.single_apply]
    simp [ite_and, Finset.sum_ite_eq, ite_mul]
  have htr : (Matrix.single j l (1 : ℝ)).trace = if j = l then 1 else 0 := by
    split_ifs with hjl
    · rw [hjl, Matrix.trace_single_eq_same]
    · exact Matrix.trace_single_eq_of_ne (c := (1 : ℝ)) j l hjl
  rw [lhs] at h
  rw [h, Matrix.smul_apply, Matrix.one_apply, htr]
  split_ifs <;> simp

/-- **`SchurOrthogonal` is exactly "irreducible of real type"** (§3.1, §9): for an orthogonal
representation `ρ : G → O(d)` with `d ≥ 1`, the Schur orthogonality relations (R2) hold if and
only if the complexification of `ρ` is irreducible (a simple object of `FDRep ℂ G`). -/
theorem schurOrthogonal_iff_simple (ρ : OrthRep G d) (hd : 0 < d) :
    SchurOrthogonal ρ ↔ Simple (rhoFD ρ) := by
  constructor
  · intro hS
    have : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast (Nat.card_pos (α := G)).ne'⟩
    rw [FDRep.simple_iff_char_is_norm_one, character_rhoFD, Nat.card_eq_fintype_card]
    have h := hS.sum_chi_sq hd
    simp only [chiC, chi_inv]
    exact_mod_cast (by simpa [sq] using h)
  · intro h
    exact schurOrthogonal_of_simple ρ hd

/-- **`SchurOrthogonal` iff the complexified character is irreducible** (§3.1, §9): for
`ρ : G → O(d)`, `d ≥ 1`, `SchurOrthogonal ρ ↔ chiC ρ ∈ IrrChar G`. (The direction `→` is
`chiC_mem_irrChar`.) -/
theorem schurOrthogonal_iff_mem_irrChar (ρ : OrthRep G d) (hd : 0 < d) :
    SchurOrthogonal ρ ↔ chiC ρ ∈ IrrChar G := by
  refine ⟨fun hS ↦ chiC_mem_irrChar hS hd, fun ⟨V, hV, hVχ⟩ ↦ ?_⟩
  have : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast (Nat.card_pos (α := G)).ne'⟩
  rw [schurOrthogonal_iff_simple ρ hd, FDRep.simple_iff_char_is_norm_one, character_rhoFD]
  have := (FDRep.simple_iff_char_is_norm_one V).1 hV
  rwa [hVχ] at this

end General

end O56

end MAIS05
