module

public import Mathlib

/-!
# Beyond `S₃`, part 1: orthogonal representations and Schur orthogonality

Paper: `paper/o56.tex`, §9 "Beyond S₃" (`sec:construct`) and Appendix F (`app:beyond`).

The paper works with a faithful irreducible representation `ρ : G → O(d)` of real type. Here:

* `OrthRep G d` is a monoid hom `G →* O(d)` (`Matrix.orthogonalGroup (Fin d) ℝ`), `mat ρ g` its
  matrix, `chi ρ g = tr ρ(g)` its (real) character, `frobG X Y = ⟨X, Y⟩_F` the Frobenius product and
  `coef ρ X g = ⟨X, ρ(g)⟩_F` the function `u_X` of the paper.
* `SchurOrthogonal ρ` is the hypothesis standing for "irreducible of real type": the Schur
  orthogonality relations `Σ_g ρ(g)_{ij} ρ(g)_{kl} = (|G|/d) δ_{ik} δ_{jl}`.

Consequences proved here (all from `SchurOrthogonal` alone):

* (R2) `SchurOrthogonal.sum_coef_smul`: `Σ_g ⟨X, ρ(g)⟩_F ρ(g) = (n/d) X`, and
  `SchurOrthogonal.sum_coef_mul`: `Σ_g u_X(g) u_Y(g) = (n/d) ⟨X, Y⟩_F`.
* Schur's lemma for class sums, `SchurOrthogonal.sum_classFun_smul`: for a class function `φ`,
  `Σ_g φ(g) ρ(g) = (Σ_g φ(g) χ(g) / d) · 1`.
* (R1) `SchurOrthogonal.sum_mat_eq_zero`, `SchurOrthogonal.sum_chi_eq_zero`: for `d ≥ 2`,
  `Σ_g ρ(g) = 0` and `Σ_g χ(g) = 0`.

Orthogonal-matrix facts: `chi_le` (`χ(g) ≤ d`), `mat_eq_one_of_chi_eq` (`χ(g) = d ⇒ ρ(g) = 1`),
`chi_lt_of_injective` (faithful `ρ`: `χ(g) < d` for `g ≠ e`).
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

namespace General

/-- An orthogonal representation `ρ : G → O(d)`, as a monoid hom into the orthogonal group. -/
abbrev OrthRep (G : Type) [Group G] (d : ℕ) : Type := G →* Matrix.orthogonalGroup (Fin d) ℝ

variable {G : Type} [Group G] [Fintype G] {d : ℕ}

/-- The matrix `ρ(g) ∈ O(d)`. -/
def mat (ρ : OrthRep G d) (g : G) : Matrix (Fin d) (Fin d) ℝ :=
  ((ρ g : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)

/-- The (real) character `χ(g) = tr ρ(g)`. -/
def chi (ρ : OrthRep G d) (g : G) : ℝ := Matrix.trace (mat ρ g)

/-- The Frobenius inner product `⟨X, Y⟩_F = Σ_{ij} X_{ij} Y_{ij} = tr(Xᵀ Y)`. -/
def frobG (X Y : Matrix (Fin d) (Fin d) ℝ) : ℝ := ∑ i, ∑ j, X i j * Y i j

/-- The function `u_X(g) = ⟨X, ρ(g)⟩_F` of the paper (§9, before `eq:Tmatrix`). -/
def coef (ρ : OrthRep G d) (X : Matrix (Fin d) (Fin d) ℝ) (g : G) : ℝ := frobG X (mat ρ g)

/-- **Schur orthogonality** for an orthogonal representation `ρ : G → O(d)`:
`Σ_g ρ(g)_{ij} ρ(g)_{kl} = (|G|/d) δ_{ik} δ_{jl}`.

This is the hypothesis used in place of the paper's "irreducible of real type". For an orthogonal
representation it is equivalent to absolute irreducibility (irreducibility of the
complexification), i.e. to "irreducible of real type". The equivalence is proved in
`General/SchurConverse.lean` (`schurOrthogonal_iff_simple`, `schurOrthogonal_iff_mem_irrChar`). For `S₃` it is `O56.rho_schur`. -/
structure SchurOrthogonal (ρ : OrthRep G d) : Prop where
  sum_mul : ∀ i j k l : Fin d, ∑ g, mat ρ g i j * mat ρ g k l
    = ((Fintype.card G : ℝ) / d) * (if i = k then 1 else 0) * (if j = l then 1 else 0)

/-! ## Orthogonal-matrix facts -/

section Basic

variable (ρ : OrthRep G d)

lemma mat_mul (g h : G) : mat ρ (g * h) = mat ρ g * mat ρ h := by
  simp [mat, map_mul]

lemma mat_one : mat ρ 1 = 1 := by
  simp [mat, map_one]

lemma mat_mul_transpose (g : G) : mat ρ g * (mat ρ g).transpose = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).1 (ρ g).2

lemma mat_transpose_mul (g : G) : (mat ρ g).transpose * mat ρ g = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 (ρ g).2

lemma mat_inv (g : G) : mat ρ g⁻¹ = (mat ρ g).transpose := by
  calc mat ρ g⁻¹ = mat ρ g⁻¹ * (mat ρ g * (mat ρ g).transpose) := by
        rw [mat_mul_transpose, Matrix.mul_one]
    _ = (mat ρ g⁻¹ * mat ρ g) * (mat ρ g).transpose := by rw [Matrix.mul_assoc]
    _ = _ := by rw [← mat_mul, inv_mul_cancel, mat_one, Matrix.one_mul]

lemma chi_one : chi ρ 1 = d := by
  simp [chi, mat_one]

lemma chi_inv (g : G) : chi ρ g⁻¹ = chi ρ g := by
  rw [chi, mat_inv, Matrix.trace_transpose, chi]

lemma chi_mul_comm (g h : G) : chi ρ (g * h) = chi ρ (h * g) := by
  rw [chi, chi, mat_mul, mat_mul, Matrix.trace_mul_comm]

lemma chi_conj (g h : G) : chi ρ (h * g * h⁻¹) = chi ρ g := by
  rw [chi_mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]

/-- The rows of an orthogonal matrix are unit vectors. -/
lemma sum_sq_row (g : G) (i : Fin d) : ∑ j, mat ρ g i j ^ 2 = 1 := by
  have h := congrFun (congrFun (mat_mul_transpose ρ g) i) i
  simpa [Matrix.mul_apply, sq] using h

lemma diag_le_one (g : G) (i : Fin d) : mat ρ g i i ≤ 1 := by
  have h := sum_sq_row ρ g i
  have h' : mat ρ g i i ^ 2 ≤ 1 := by
    rw [← h]
    exact Finset.single_le_sum (f := fun j ↦ mat ρ g i j ^ 2) (fun j _ ↦ sq_nonneg _)
      (Finset.mem_univ i)
  nlinarith [sq_nonneg (mat ρ g i i - 1)]

/-- `χ(g) ≤ d`. -/
lemma chi_le (g : G) : chi ρ g ≤ d := by
  have : chi ρ g ≤ ∑ _i : Fin d, (1 : ℝ) := by
    rw [chi, Matrix.trace]
    exact Finset.sum_le_sum fun i _ ↦ diag_le_one ρ g i
  simpa using this

/-- If `χ(g) = d` then `ρ(g) = 1`. -/
lemma mat_eq_one_of_chi_eq {g : G} (h : chi ρ g = d) : mat ρ g = 1 := by
  have hdiag : ∀ i, mat ρ g i i = 1 := by
    have hsum : ∑ i : Fin d, (1 - mat ρ g i i) = 0 := by
      have h' : ∑ i, mat ρ g i i = d := h
      rw [Finset.sum_sub_distrib, h']
      simp
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sub_nonneg.2 (diag_le_one ρ g i))).1
      hsum i (Finset.mem_univ i)
    linarith
  ext i j
  rw [Matrix.one_apply]
  split_ifs with hij
  · subst hij; exact hdiag i
  · have h1 := sum_sq_row ρ g i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i] at h1
    have h2 : ∑ k ∈ Finset.univ.erase i, mat ρ g i k ^ 2 = 0 := by linarith
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg (mat ρ g i k))).1 h2 j
      (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this

/-- For a faithful `ρ`, `χ(g) < d` for every `g ≠ e`. -/
lemma chi_lt_of_injective (hinj : Function.Injective ρ) {g : G} (hg : g ≠ 1) : chi ρ g < d := by
  refine lt_of_le_of_ne (chi_le ρ g) fun h ↦ hg (hinj ?_)
  apply Subtype.ext
  have := mat_eq_one_of_chi_eq ρ h
  rw [map_one]
  exact this

end Basic

/-! ## Frobenius product -/

lemma frobG_eq_trace (X Y : Matrix (Fin d) (Fin d) ℝ) :
    frobG X Y = Matrix.trace (X.transpose * Y) := by
  simp [frobG, Matrix.trace, Matrix.mul_apply]
  rw [Finset.sum_comm]

lemma frobG_comm (X Y : Matrix (Fin d) (Fin d) ℝ) : frobG X Y = frobG Y X := by
  simp only [frobG, mul_comm]

lemma frobG_sum {ι : Type*} (s : Finset ι) (X : Matrix (Fin d) (Fin d) ℝ)
    (Y : ι → Matrix (Fin d) (Fin d) ℝ) :
    frobG X (∑ t ∈ s, Y t) = ∑ t ∈ s, frobG X (Y t) := by
  simp only [frobG_eq_trace, Matrix.mul_sum, Matrix.trace_sum]

lemma frobG_smul (X Y : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) :
    frobG X (c • Y) = c * frobG X Y := by
  simp only [frobG_eq_trace, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

lemma frobG_one (X : Matrix (Fin d) (Fin d) ℝ) : frobG X 1 = Matrix.trace X := by
  simp [frobG_eq_trace]

/-- `⟨X, A B⟩_F = ⟨Aᵀ X, B⟩_F`. -/
lemma frobG_mul_left (X A B : Matrix (Fin d) (Fin d) ℝ) :
    frobG X (A * B) = frobG (A.transpose * X) B := by
  simp only [frobG_eq_trace, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- `⟨X, A B⟩_F = ⟨X Bᵀ, A⟩_F`. -/
lemma frobG_mul_right (X A B : Matrix (Fin d) (Fin d) ℝ) :
    frobG X (A * B) = frobG (X * B.transpose) A := by
  simp only [frobG_eq_trace, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

lemma frobG_transpose (X Y : Matrix (Fin d) (Fin d) ℝ) :
    frobG X.transpose Y.transpose = frobG X Y := by
  simp only [frobG, Matrix.transpose_apply]
  rw [Finset.sum_comm]

/-! ## Consequences of Schur orthogonality -/

namespace SchurOrthogonal

variable {ρ : OrthRep G d} (hS : SchurOrthogonal ρ)
include hS

/-- Contracting one index pair of the Schur relations. -/
lemma sum_contract (X : Matrix (Fin d) (Fin d) ℝ) (k l : Fin d) :
    ∑ g, coef ρ X g * mat ρ g k l = ((Fintype.card G : ℝ) / d) * X k l := by
  have e : ∀ g, coef ρ X g * mat ρ g k l
      = ∑ i, ∑ j, X i j * (mat ρ g i j * mat ρ g k l) := by
    intro g
    simp only [coef, frobG, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [e]
  rw [Finset.sum_comm]
  have : ∀ i : Fin d, ∑ g : G, ∑ j, X i j * (mat ρ g i j * mat ρ g k l)
      = ∑ j, X i j * ∑ g, mat ρ g i j * mat ρ g k l := by
    intro i
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  simp only [this, hS.sum_mul]
  simp [mul_comm]

/-- **(R2)** of the paper (used for `eq:Tmatrix` and `thm:config`): `Σ_g ⟨X, ρ(g)⟩_F ρ(g) = (n/d) X`. -/
theorem sum_coef_smul (X : Matrix (Fin d) (Fin d) ℝ) :
    ∑ g, coef ρ X g • mat ρ g = ((Fintype.card G : ℝ) / d) • X := by
  ext k l
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact hS.sum_contract X k l

/-- **(R2)** `Σ_g u_X(g) u_Y(g) = (n/d) ⟨X, Y⟩_F`; in particular `‖u_X‖² = (n/d)‖X‖_F²`. -/
theorem sum_coef_mul (X Y : Matrix (Fin d) (Fin d) ℝ) :
    ∑ g, coef ρ X g * coef ρ Y g = ((Fintype.card G : ℝ) / d) * frobG X Y := by
  have h : ∑ g, coef ρ X g * coef ρ Y g = frobG Y (∑ g, coef ρ X g • mat ρ g) := by
    rw [frobG_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [frobG_smul]
    rfl
  rw [h, hS.sum_coef_smul, frobG_smul, frobG_comm]

/-- **Schur's lemma** in averaged form: a matrix `C` with `ρ(h) C ρ(h)ᵀ = C` for every `h` is
the scalar `(tr C / d) · 1`. -/
theorem eq_smul_one_of_conj (C : Matrix (Fin d) (Fin d) ℝ)
    (hconj : ∀ h, mat ρ h * C * (mat ρ h).transpose = C) :
    C = (Matrix.trace C / d) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hn : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  ext i l
  have hsum : ∑ h : G, (mat ρ h * C * (mat ρ h).transpose) i l
      = (Fintype.card G : ℝ) * C i l := by
    simp only [hconj, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have key : (Fintype.card G : ℝ) * C i l
      = ((Fintype.card G : ℝ) / d) * (if i = l then 1 else 0) * Matrix.trace C := by
    rw [← hsum]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    have : ∀ h : G, ∑ k, ∑ j, mat ρ h i j * C j k * mat ρ h l k
        = ∑ j, ∑ k, C j k * (mat ρ h i j * mat ρ h l k) := by
      intro h; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [this]
    rw [Finset.sum_comm]
    have : ∀ j : Fin d, ∑ h : G, ∑ k, C j k * (mat ρ h i j * mat ρ h l k)
        = ∑ k, C j k * ∑ h : G, mat ρ h i j * mat ρ h l k := by
      intro j; rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    simp only [this, hS.sum_mul]
    simp only [Matrix.trace, Matrix.diag]
    by_cases hil : i = l
    · simp [hil, Finset.mul_sum, mul_comm]
    · simp [hil]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; exact i.elim0
  · have hd' : (d : ℝ) ≠ 0 := by positivity
    field_simp at key ⊢
    split_ifs at key ⊢ <;> linear_combination key

/-- **Schur's lemma for class sums.** For a class function `φ`,
`Σ_g φ(g) ρ(g) = (Σ_g φ(g) χ(g) / d) · 1`. -/
theorem sum_classFun_smul (φ : G → ℝ) (hφ : ∀ g h, φ (h * g * h⁻¹) = φ g) :
    ∑ g, φ g • mat ρ g = ((∑ g, φ g * chi ρ g) / d) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hconj : ∀ h, mat ρ h * (∑ g, φ g • mat ρ g) * (mat ρ h).transpose
      = ∑ g, φ g • mat ρ g := by
    intro h
    have e1 : mat ρ h * (∑ g, φ g • mat ρ g) * (mat ρ h).transpose
        = ∑ g, φ g • mat ρ (h * g * h⁻¹) := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [mat_mul, mat_mul, mat_inv, Matrix.mul_smul, Matrix.smul_mul]
    rw [e1]
    have := Equiv.sum_comp (MulAut.conj h).toEquiv (fun g ↦ φ g • mat ρ g)
    simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply] at this
    calc ∑ g, φ g • mat ρ (h * g * h⁻¹) = ∑ g, φ (h * g * h⁻¹) • mat ρ (h * g * h⁻¹) :=
          Finset.sum_congr rfl fun g _ ↦ by rw [hφ]
      _ = _ := this
  have htr : Matrix.trace (∑ g, φ g • mat ρ g) = ∑ g, φ g * chi ρ g := by
    rw [Matrix.trace_sum]
    simp [chi, Matrix.trace_smul]
  rw [← htr]
  exact hS.eq_smul_one_of_conj _ hconj

/-- `Σ_g ρ(g) ρ(h) ...`: the averaged matrix `P = Σ_g ρ(g)` is left invariant. -/
lemma mat_mul_sum (h : G) : mat ρ h * ∑ g, mat ρ g = ∑ g, mat ρ g := by
  rw [Matrix.mul_sum]
  simp only [← mat_mul]
  exact Equiv.sum_comp (Equiv.mulLeft h) (mat ρ)

/-- **(R1)** For `d ≥ 2`, `Σ_g ρ(g) = 0` (`ρ` has no invariant vectors). -/
theorem sum_mat_eq_zero (hd : 2 ≤ d) : ∑ g, mat ρ g = 0 := by
  obtain ⟨P, hP⟩ : ∃ P, P = ∑ g, mat ρ g := ⟨_, rfl⟩
  rw [← hP]
  have hn : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hd' : (d : ℝ) ≠ 0 := by have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
                               exact this.ne'
  -- `P_ab P_il = (n/d) δ_ia P_bl`
  have key : ∀ a b i l : Fin d,
      P a b * P i l = ((Fintype.card G : ℝ) / d) * (if i = a then 1 else 0) * P b l := by
    intro a b i l
    have hinv : ∀ h, P i l = ∑ j, mat ρ h i j * P j l := by
      intro h
      have := congrFun (congrFun (hS.mat_mul_sum h) i) l
      rw [Matrix.mul_apply, ← hP] at this
      exact this.symm
    calc P a b * P i l = ∑ h : G, mat ρ h a b * P i l := by
          rw [hP, Matrix.sum_apply, Finset.sum_mul]
      _ = ∑ h : G, ∑ j, P j l * (mat ρ h i j * mat ρ h a b) := by
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          rw [hinv h, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ j, P j l * ∑ h : G, mat ρ h i j * mat ρ h a b := by
          rw [Finset.sum_comm]; simp only [Finset.mul_sum]
      _ = _ := by
          simp only [hS.sum_mul]
          by_cases hia : i = a
          · simp [hia, mul_comm]
          · simp [hia]
  ext b l
  set i0 : Fin d := ⟨0, by omega⟩
  set i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have e1 := key i0 b i0 l
  have e2 := key i1 b i1 l
  have e3 := key i1 b i0 l
  have e4 := key i0 b i1 l
  simp only [ite_true, h01, Ne.symm h01, ite_false, mul_zero, zero_mul, mul_one] at e1 e2 e3 e4
  have hsq : (((Fintype.card G : ℝ) / d) * P b l) ^ 2 = 0 := by
    calc (((Fintype.card G : ℝ) / d) * P b l) ^ 2
        = (P i0 b * P i0 l) * (P i1 b * P i1 l) := by rw [e1, e2]; ring
      _ = (P i1 b * P i0 l) * (P i0 b * P i1 l) := by ring
      _ = 0 := by rw [e3]; ring
  have : ((Fintype.card G : ℝ) / d) * P b l = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hsq
  simpa [hn, hd'] using this

/-- **(R1)** For `d ≥ 2`, `Σ_g χ(g) = 0`. -/
theorem sum_chi_eq_zero (hd : 2 ≤ d) : ∑ g, chi ρ g = 0 := by
  simp only [chi]
  rw [← Matrix.trace_sum, hS.sum_mat_eq_zero hd, Matrix.trace_zero]

/-- (R1) for `χ` itself (`‖χ‖² = 1` in the normalized product): `Σ_g χ(g)² = n` (for `d ≥ 1`). -/
theorem sum_chi_sq (hd : 0 < d) : ∑ g, chi ρ g ^ 2 = Fintype.card G := by
  have : ∀ g, chi ρ g ^ 2 = ∑ i, ∑ k, mat ρ g i i * mat ρ g k k := by
    intro g
    simp only [chi, Matrix.trace, Matrix.diag, sq, Finset.sum_mul_sum]
  simp only [this]
  rw [Finset.sum_comm]
  have : ∀ i : Fin d, ∑ g : G, ∑ k, mat ρ g i i * mat ρ g k k
      = ∑ k, ∑ g : G, mat ρ g i i * mat ρ g k k := fun i ↦ Finset.sum_comm
  simp only [this, hS.sum_mul]
  have hd' : (d : ℝ) ≠ 0 := by positivity
  simp [Finset.sum_ite_eq]
  field_simp

end SchurOrthogonal

end General

end O56

end MAIS05
