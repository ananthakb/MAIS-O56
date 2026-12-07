module

public import MAIS05Research.O56Refute.General.Hessian

/-!
# Beyond `S₃`: the isotypic projection onto `V_{[ρ]}` and the rotation of the `ρ`-part

Paper: `paper/o56.tex`, §9 `thm:config`(6) and `prop:alias`. The symmetry group
`O(d)² × O(d)^ℓ` of `thm:config`(6) acts "by `X ↦ R₁ X R₃ᵀ`, … on the `V_{[ρ]}`-coordinates of
the neurons, and trivially on all other coordinates". To give this a meaning on every parameter
(not only on parameters in `V_{[ρ]}³`) one needs the orthogonal decomposition
`ℝ^G = V_{[ρ]} ⊕ V_{[ρ]}^⟂`. This file builds it from `SchurOrthogonal ρ` alone:

* `fcoef ρ u = (d/n) Σ_g u(g) ρ(g)`: the matrix coordinate of the `V_{[ρ]}`-part of `u`
  (`fcoef_coef : fcoef (u_X) = X`), so `u = u_{fcoef u} + perpPart u` with
  `perpPart u ⟂ V_{[ρ]}` (`sum_perpPart_mul_coef`);
* `rotFun ρ A B u = perpPart u + u_{A · fcoef u · Bᵀ}`: the map `X ↦ A X Bᵀ` on the
  `V_{[ρ]}`-coordinate, identity on `V_{[ρ]}^⟂`. It is linear, compatible with products
  (`rotFun_rotFun`), sends `u_X` to `u_{AXBᵀ}` (`rotFun_coef`) and preserves the inner product of
  `ℝ^G` when `A, B` are orthogonal (`sum_rotFun_mul`);
* `trilin_decomp`: for a class function `φ` (more precisely, whenever
  `Σ_g φ(g)ρ(g) = λ·1`), the trilinear form `Σ φ(abc⁻¹)u(a)v(b)w(c)` splits as
  `λ (n/d)² ⟨X, Z Yᵀ⟩_F + (the same form on the V_{[ρ]}^⟂-parts)`, with `X, Y, Z` the
  `V_{[ρ]}`-coordinates: there are no mixed terms. This is the part of `lem:split` that is needed
  for the invariance of `F` in `thm:config`(6); it does **not** need the expansion of `ν_S` in
  irreducible characters.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

namespace General

variable {G : Type} [Group G] [Fintype G] {d : ℕ}

/-! ## Linearity of `coef` and `frobG` in the first argument -/

/-- Auxiliary lemma for `thm:config`(6) and `lem:split` (Single-irrep configurations; Isotypic
splitting). -/
lemma frobG_add_left (X Y Z : Matrix (Fin d) (Fin d) ℝ) :
    frobG (X + Y) Z = frobG X Z + frobG Y Z := by
  simp only [frobG, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- Auxiliary lemma for `thm:config`(6) and `lem:split` (Single-irrep configurations; Isotypic
splitting). -/
lemma frobG_sub_left (X Y Z : Matrix (Fin d) (Fin d) ℝ) :
    frobG (X - Y) Z = frobG X Z - frobG Y Z := by
  simp only [frobG, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Auxiliary lemma for `thm:config`(6) and `lem:split` (Single-irrep configurations; Isotypic
splitting). -/
lemma frobG_smul_left (X Z : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) :
    frobG (c • X) Z = c * frobG X Z := by
  rw [frobG_comm, frobG_smul, frobG_comm]

/-- Auxiliary lemma for `thm:config`(6) and `lem:split` (Single-irrep configurations; Isotypic
splitting). -/
lemma frobG_zero_left (Z : Matrix (Fin d) (Fin d) ℝ) : frobG 0 Z = 0 := by
  simp [frobG]

variable (ρ : OrthRep G d)

/-- Auxiliary lemma for `thm:config`(6) and `lem:split` (Single-irrep configurations; Isotypic
splitting). -/
lemma coef_add (X Y : Matrix (Fin d) (Fin d) ℝ) (g : G) :
    coef ρ (X + Y) g = coef ρ X g + coef ρ Y g := frobG_add_left _ _ _

/-- Auxiliary lemma for `thm:config`(6) and `lem:split` (Single-irrep configurations; Isotypic
splitting). -/
lemma coef_sub (X Y : Matrix (Fin d) (Fin d) ℝ) (g : G) :
    coef ρ (X - Y) g = coef ρ X g - coef ρ Y g := frobG_sub_left _ _ _

/-- Auxiliary lemma for `thm:config`(6) and `lem:split` (Single-irrep configurations; Isotypic
splitting). -/
lemma coef_smul (c : ℝ) (X : Matrix (Fin d) (Fin d) ℝ) (g : G) :
    coef ρ (c • X) g = c * coef ρ X g := frobG_smul_left _ _ _

/-- Auxiliary lemma for `thm:config`(6) and `lem:split` (Single-irrep configurations; Isotypic
splitting). -/
lemma coef_zero (g : G) : coef ρ 0 g = 0 := frobG_zero_left _

/-- `⟨R₁ X R₂ᵀ, R₁ Y R₂ᵀ⟩_F = ⟨X, Y⟩_F` for orthogonal `R₁, R₂`. (Used for `thm:config`(6) and
`lem:split` (Single-irrep configurations; Isotypic splitting).) -/
lemma frobG_conj {R₁ R₂ : Matrix (Fin d) (Fin d) ℝ} (h₁ : R₁.transpose * R₁ = 1)
    (h₂ : R₂.transpose * R₂ = 1) (X Y : Matrix (Fin d) (Fin d) ℝ) :
    frobG (R₁ * X * R₂.transpose) (R₁ * Y * R₂.transpose) = frobG X Y := by
  rw [frobG_eq_trace, frobG_eq_trace]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
  calc Matrix.trace (R₂ * (X.transpose * R₁.transpose) * (R₁ * Y * R₂.transpose))
      = Matrix.trace (R₂ * (X.transpose * (R₁.transpose * R₁) * Y) * R₂.transpose) := by
        simp only [Matrix.mul_assoc]
    _ = Matrix.trace (R₂.transpose * R₂ * (X.transpose * Y)) := by
        rw [h₁, Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    _ = _ := by rw [h₂, Matrix.one_mul]

/-! ## The Fourier coefficient and the isotypic projection -/

/-- The `V_{[ρ]}`-coordinate of `u : G → ℝ`: `X(u) = (d/n) Σ_g u(g) ρ(g)`, so that the
`V_{[ρ]}`-part of `u` is `u_{X(u)} = coef ρ (X(u))`. -/
def fcoef (u : G → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ((d : ℝ) / Fintype.card G) • ∑ g, u g • mat ρ g

/-- The component of `u` orthogonal to `V_{[ρ]}`: `u − u_{X(u)}`. -/
def perpPart (u : G → ℝ) : G → ℝ := fun g ↦ u g - coef ρ (fcoef ρ u) g

/-- Auxiliary lemma for `thm:config`(6) and `lem:split` (Single-irrep configurations; Isotypic
splitting). -/
lemma fcoef_add (u v : G → ℝ) : fcoef ρ (u + v) = fcoef ρ u + fcoef ρ v := by
  simp only [fcoef, Pi.add_apply, add_smul, Finset.sum_add_distrib, smul_add]

/-- Auxiliary lemma for `thm:config`(6) and `lem:split` (Single-irrep configurations; Isotypic
splitting). -/
lemma fcoef_smul (c : ℝ) (u : G → ℝ) : fcoef ρ (c • u) = c • fcoef ρ u := by
  simp only [fcoef, Pi.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum]
  rw [smul_comm]

/-- Auxiliary lemma for `thm:config`(6) and `lem:split` (Single-irrep configurations; Isotypic
splitting). -/
lemma eq_perpPart_add (u : G → ℝ) (g : G) : u g = perpPart ρ u g + coef ρ (fcoef ρ u) g := by
  simp [perpPart]

variable {ρ} (hS : SchurOrthogonal ρ) (hd : 0 < d)
include hS hd

/-- `X(u_X) = X`. (Used for `thm:config`(6) and `lem:split` (Single-irrep configurations; Isotypic
splitting).) -/
theorem fcoef_coef (X : Matrix (Fin d) (Fin d) ℝ) : fcoef ρ (coef ρ X) = X := by
  have hn : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [fcoef, hS.sum_coef_smul, smul_smul]
  rw [show (d : ℝ) / Fintype.card G * (Fintype.card G / d) = 1 by field_simp, one_smul]

omit hS in
/-- `Σ_g u(g) u_Y(g) = (n/d) ⟨X(u), Y⟩_F`. (Used for `thm:config`(6) and `lem:split` (Single-irrep
configurations; Isotypic splitting).) -/
theorem sum_mul_coef (u : G → ℝ) (Y : Matrix (Fin d) (Fin d) ℝ) :
    ∑ g, u g * coef ρ Y g = ((Fintype.card G : ℝ) / d) * frobG (fcoef ρ u) Y := by
  have hn : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have h : ∑ g, u g * coef ρ Y g = frobG Y (∑ g, u g • mat ρ g) := by
    rw [frobG_sum]
    exact Finset.sum_congr rfl fun g _ ↦ by rw [frobG_smul]; rfl
  rw [h, fcoef, frobG_comm, frobG_smul_left, ← mul_assoc,
    show (Fintype.card G : ℝ) / d * (d / Fintype.card G) = 1 by field_simp, one_mul]

/-- The `V_{[ρ]}^⟂`-part is orthogonal to `V_{[ρ]}`: `Σ_g u_⟂(g) u_Y(g) = 0`. (Used for
`thm:config`(6) and `lem:split` (Single-irrep configurations; Isotypic splitting).) -/
theorem sum_perpPart_mul_coef (u : G → ℝ) (Y : Matrix (Fin d) (Fin d) ℝ) :
    ∑ g, perpPart ρ u g * coef ρ Y g = 0 := by
  simp only [perpPart, sub_mul, Finset.sum_sub_distrib, sum_mul_coef hd, fcoef_coef hS hd]
  ring

/-- `X(u_⟂) = 0`. (Used for `thm:config`(6) and `lem:split` (Single-irrep configurations; Isotypic
splitting).) -/
theorem fcoef_perpPart (u : G → ℝ) : fcoef ρ (perpPart ρ u) = 0 := by
  have h : perpPart ρ u = u - coef ρ (fcoef ρ u) := rfl
  rw [h, sub_eq_add_neg, fcoef_add, ← neg_one_smul ℝ (coef ρ _), fcoef_smul, fcoef_coef hS hd]
  simp

/-- `(u_⟂)_⟂ = u_⟂`. (Used for `thm:config`(6) and `lem:split` (Single-irrep configurations;
Isotypic splitting).) -/
theorem perpPart_perpPart (u : G → ℝ) : perpPart ρ (perpPart ρ u) = perpPart ρ u := by
  funext g
  simp [perpPart, fcoef_perpPart hS hd, coef_zero]

/-- `(u_X)_⟂ = 0`. (Used for `thm:config`(6) and `lem:split` (Single-irrep configurations; Isotypic
splitting).) -/
theorem perpPart_coef (X : Matrix (Fin d) (Fin d) ℝ) : perpPart ρ (coef ρ X) = 0 := by
  funext g
  simp [perpPart, fcoef_coef hS hd]

/-- The Pythagorean form of the inner product of `ℝ^G` along `V_{[ρ]} ⊕ V_{[ρ]}^⟂`. (Used for
`thm:config`(6) and `lem:split` (Single-irrep configurations; Isotypic splitting).) -/
theorem sum_perp_add_coef_mul (u v : G → ℝ) (Z W : Matrix (Fin d) (Fin d) ℝ) :
    ∑ g, (perpPart ρ u g + coef ρ Z g) * (perpPart ρ v g + coef ρ W g)
      = ∑ g, perpPart ρ u g * perpPart ρ v g + ((Fintype.card G : ℝ) / d) * frobG Z W := by
  have e : ∀ g, (perpPart ρ u g + coef ρ Z g) * (perpPart ρ v g + coef ρ W g)
      = perpPart ρ u g * perpPart ρ v g + perpPart ρ u g * coef ρ W g
        + perpPart ρ v g * coef ρ Z g + coef ρ Z g * coef ρ W g := fun g ↦ by ring
  simp only [e, Finset.sum_add_distrib, sum_perpPart_mul_coef hS hd, hS.sum_coef_mul]
  ring

omit hS hd

/-! ## The rotation of the `V_{[ρ]}`-part -/

variable (ρ) in
/-- `X ↦ A X Bᵀ` on the `V_{[ρ]}`-coordinate of `u`, identity on its `V_{[ρ]}^⟂`-part:
`rotFun A B u = u_⟂ + u_{A X(u) Bᵀ}`. -/
def rotFun (A B : Matrix (Fin d) (Fin d) ℝ) (u : G → ℝ) : G → ℝ :=
  fun g ↦ perpPart ρ u g + coef ρ (A * fcoef ρ u * B.transpose) g

/-- Auxiliary lemma for `thm:config`(6) and `lem:split` (Single-irrep configurations; Isotypic
splitting). -/
lemma perpPart_add (u v : G → ℝ) : perpPart ρ (u + v) = perpPart ρ u + perpPart ρ v := by
  funext g; simp only [perpPart, Pi.add_apply, fcoef_add, coef_add]; ring

/-- Auxiliary lemma for `thm:config`(6) and `lem:split` (Single-irrep configurations; Isotypic
splitting). -/
lemma perpPart_smul (c : ℝ) (u : G → ℝ) : perpPart ρ (c • u) = c • perpPart ρ u := by
  funext g; simp only [perpPart, Pi.smul_apply, smul_eq_mul, fcoef_smul, coef_smul]; ring

/-- Auxiliary lemma for `thm:config`(6) and `lem:split` (Single-irrep configurations; Isotypic
splitting). -/
lemma rotFun_add (A B : Matrix (Fin d) (Fin d) ℝ) (u v : G → ℝ) :
    rotFun ρ A B (u + v) = rotFun ρ A B u + rotFun ρ A B v := by
  funext g
  simp only [rotFun, Pi.add_apply, perpPart_add, fcoef_add, Matrix.mul_add, Matrix.add_mul,
    coef_add]
  ring

/-- Auxiliary lemma for `thm:config`(6) and `lem:split` (Single-irrep configurations; Isotypic
splitting). -/
lemma rotFun_smul (A B : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (u : G → ℝ) :
    rotFun ρ A B (c • u) = c • rotFun ρ A B u := by
  funext g
  simp only [rotFun, Pi.smul_apply, smul_eq_mul, perpPart_smul, fcoef_smul, Matrix.mul_smul,
    Matrix.smul_mul, coef_smul]
  ring

/-- Auxiliary lemma for `thm:config`(6) and `lem:split` (Single-irrep configurations; Isotypic
splitting). -/
lemma rotFun_one (u : G → ℝ) : rotFun ρ 1 1 u = u := by
  funext g
  simp only [rotFun, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
  exact (eq_perpPart_add ρ u g).symm

include hS hd

/-- `X(rotFun A B u) = A X(u) Bᵀ`. (Used for `thm:config`(6) and `lem:split` (Single-irrep
configurations; Isotypic splitting).) -/
theorem fcoef_rotFun (A B : Matrix (Fin d) (Fin d) ℝ) (u : G → ℝ) :
    fcoef ρ (rotFun ρ A B u) = A * fcoef ρ u * B.transpose := by
  have h : rotFun ρ A B u = perpPart ρ u + coef ρ (A * fcoef ρ u * B.transpose) := rfl
  rw [h, fcoef_add, fcoef_perpPart hS hd, fcoef_coef hS hd, zero_add]

/-- `rotFun` does not change the `V_{[ρ]}^⟂`-part. (Used for `thm:config`(6) and `lem:split`
(Single-irrep configurations; Isotypic splitting).) -/
theorem perpPart_rotFun (A B : Matrix (Fin d) (Fin d) ℝ) (u : G → ℝ) :
    perpPart ρ (rotFun ρ A B u) = perpPart ρ u := by
  have h : rotFun ρ A B u = perpPart ρ u + coef ρ (A * fcoef ρ u * B.transpose) := rfl
  rw [h, perpPart_add, perpPart_perpPart hS hd, perpPart_coef hS hd, add_zero]

/-- `rotFun A B u_X = u_{A X Bᵀ}`. (Used for `thm:config`(6) and `lem:split` (Single-irrep
configurations; Isotypic splitting).) -/
theorem rotFun_coef (A B : Matrix (Fin d) (Fin d) ℝ) (X : Matrix (Fin d) (Fin d) ℝ) :
    rotFun ρ A B (coef ρ X) = coef ρ (A * X * B.transpose) := by
  funext g
  simp [rotFun, perpPart_coef hS hd, fcoef_coef hS hd]

/-- `rotFun A B ∘ rotFun A' B' = rotFun (A A') (B B')`. (Used for `thm:config`(6) and `lem:split`
(Single-irrep configurations; Isotypic splitting).) -/
theorem rotFun_rotFun (A B A' B' : Matrix (Fin d) (Fin d) ℝ) (u : G → ℝ) :
    rotFun ρ A B (rotFun ρ A' B' u) = rotFun ρ (A * A') (B * B') u := by
  funext g
  simp only [rotFun, perpPart_rotFun hS hd, fcoef_rotFun hS hd, Matrix.transpose_mul,
    Matrix.mul_assoc]

/-- `rotFun A B` preserves the inner product of `ℝ^G` for orthogonal `A, B`. (Used for
`thm:config`(6) and `lem:split` (Single-irrep configurations; Isotypic splitting).) -/
theorem sum_rotFun_mul {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.transpose * A = 1)
    (hB : B.transpose * B = 1) (u v : G → ℝ) :
    ∑ g, rotFun ρ A B u g * rotFun ρ A B v g = ∑ g, u g * v g := by
  have e : ∑ g, u g * v g = ∑ g, (perpPart ρ u g + coef ρ (fcoef ρ u) g)
      * (perpPart ρ v g + coef ρ (fcoef ρ v) g) :=
    Finset.sum_congr rfl fun g _ ↦ by rw [← eq_perpPart_add, ← eq_perpPart_add]
  rw [e, sum_perp_add_coef_mul hS hd]
  simp only [rotFun]
  rw [sum_perp_add_coef_mul hS hd, frobG_conj hA hB]

/-! ## No mixed terms in the trilinear form of a class function -/

omit hS hd in
/-- Auxiliary lemma for `thm:config`(6) and `lem:split` (Single-irrep configurations; Isotypic
splitting). -/
lemma trilin_eq_bca (φ u v w : G → ℝ) :
    trilin φ u v w = ∑ b, ∑ c, v b * w c * ∑ a, φ (a * b * c⁻¹) * u a := by
  simp only [trilin, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

omit hS hd in
/-- Auxiliary lemma for `thm:config`(6) and `lem:split` (Single-irrep configurations; Isotypic
splitting). -/
lemma trilin_eq_acb (φ u v w : G → ℝ) :
    trilin φ u v w = ∑ a, ∑ c, u a * w c * ∑ b, φ (a * b * c⁻¹) * v b := by
  simp only [trilin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

omit hS hd in
/-- Auxiliary lemma for `thm:config`(6) and `lem:split` (Single-irrep configurations; Isotypic
splitting). -/
lemma trilin_eq_abc (φ u v w : G → ℝ) :
    trilin φ u v w = ∑ a, ∑ b, u a * v b * ∑ c, φ (a * b * c⁻¹) * w c := by
  simp only [trilin, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

omit hS hd in
/-- Auxiliary lemma for `thm:config`(6) and `lem:split` (Single-irrep configurations; Isotypic
splitting). -/
lemma trilin_add_left (φ u u' v w : G → ℝ) :
    trilin φ (u + u') v w = trilin φ u v w + trilin φ u' v w := by
  simp only [trilin, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

omit hS hd in
/-- Auxiliary lemma for `thm:config`(6) and `lem:split` (Single-irrep configurations; Isotypic
splitting). -/
lemma trilin_add_mid (φ u v v' w : G → ℝ) :
    trilin φ u (v + v') w = trilin φ u v w + trilin φ u v' w := by
  simp only [trilin, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

omit hS hd in
/-- Auxiliary lemma for `thm:config`(6) and `lem:split` (Single-irrep configurations; Isotypic
splitting). -/
lemma trilin_add_right (φ u v w w' : G → ℝ) :
    trilin φ u v (w + w') = trilin φ u v w + trilin φ u v w' := by
  simp only [trilin, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

section Trilin

variable {φ : G → ℝ} {lam : ℝ}
  (hN : ∑ g, φ g • mat ρ g = lam • (1 : Matrix (Fin d) (Fin d) ℝ))
include hN

/-- The pure `V_{[ρ]}` term: `trilin φ u_X u_Y u_Z = λ (n/d)² ⟨X, Z Yᵀ⟩_F` (`eq:Tmatrix`). (Used for
`thm:config`(6) and `lem:split` (Single-irrep configurations; Isotypic splitting).) -/
theorem trilin_coef (X Y Z : Matrix (Fin d) (Fin d) ℝ) :
    trilin φ (coef ρ X) (coef ρ Y) (coef ρ Z)
      = lam * ((Fintype.card G : ℝ) / d) ^ 2 * frobG X (Z * Y.transpose) := by
  rw [trilin_eq_u]
  simp only [sum_bc_coef hS hN]
  have : ∑ a, coef ρ X a * (lam * ((Fintype.card G : ℝ) / d) * coef ρ (Z * Y.transpose) a)
      = lam * ((Fintype.card G : ℝ) / d) * ∑ a, coef ρ X a * coef ρ (Z * Y.transpose) a := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [this, hS.sum_coef_mul]
  ring

/-- Auxiliary lemma for `thm:config`(6) and `lem:split` (Single-irrep configurations; Isotypic
splitting). -/
lemma trilin_mixed1 (u : G → ℝ) (Y Z : Matrix (Fin d) (Fin d) ℝ) :
    trilin φ (perpPart ρ u) (coef ρ Y) (coef ρ Z) = 0 := by
  rw [trilin_eq_u]
  simp only [sum_bc_coef hS hN]
  have : ∀ a, perpPart ρ u a * (lam * ((Fintype.card G : ℝ) / d) * coef ρ (Z * Y.transpose) a)
      = lam * ((Fintype.card G : ℝ) / d) * (perpPart ρ u a * coef ρ (Z * Y.transpose) a) :=
    fun a ↦ by ring
  rw [Finset.sum_congr rfl fun a _ ↦ this a, ← Finset.mul_sum, sum_perpPart_mul_coef hS hd,
    mul_zero]

/-- Auxiliary lemma for `thm:config`(6) and `lem:split` (Single-irrep configurations; Isotypic
splitting). -/
lemma trilin_mixed2 (v : G → ℝ) (X Z : Matrix (Fin d) (Fin d) ℝ) :
    trilin φ (coef ρ X) (perpPart ρ v) (coef ρ Z) = 0 := by
  rw [trilin_eq_v]
  simp only [sum_ac_coef hS hN]
  have : ∀ b, perpPart ρ v b * (lam * ((Fintype.card G : ℝ) / d) * coef ρ (X.transpose * Z) b)
      = lam * ((Fintype.card G : ℝ) / d) * (perpPart ρ v b * coef ρ (X.transpose * Z) b) :=
    fun b ↦ by ring
  rw [Finset.sum_congr rfl fun b _ ↦ this b, ← Finset.mul_sum, sum_perpPart_mul_coef hS hd,
    mul_zero]

/-- Auxiliary lemma for `thm:config`(6) and `lem:split` (Single-irrep configurations; Isotypic
splitting). -/
lemma trilin_mixed3 (w : G → ℝ) (X Y : Matrix (Fin d) (Fin d) ℝ) :
    trilin φ (coef ρ X) (coef ρ Y) (perpPart ρ w) = 0 := by
  rw [trilin_eq_w]
  simp only [sum_ab_coef hS hN]
  have : ∀ c, perpPart ρ w c * (lam * ((Fintype.card G : ℝ) / d) * coef ρ (X * Y) c)
      = lam * ((Fintype.card G : ℝ) / d) * (perpPart ρ w c * coef ρ (X * Y) c) :=
    fun c ↦ by ring
  rw [Finset.sum_congr rfl fun c _ ↦ this c, ← Finset.mul_sum, sum_perpPart_mul_coef hS hd,
    mul_zero]

/-- Auxiliary lemma for `thm:config`(6) and `lem:split` (Single-irrep configurations; Isotypic
splitting). -/
lemma trilin_mixed4 (v w : G → ℝ) (X : Matrix (Fin d) (Fin d) ℝ) :
    trilin φ (coef ρ X) (perpPart ρ v) (perpPart ρ w) = 0 := by
  rw [trilin_eq_bca]
  simp only [sum_a_coef hN]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  have : ∀ b, perpPart ρ v b * perpPart ρ w c * (lam * frobG X (mat ρ c * (mat ρ b).transpose))
      = lam * perpPart ρ w c * (perpPart ρ v b * coef ρ (X.transpose * mat ρ c) b) := by
    intro b
    have h : frobG X (mat ρ c * (mat ρ b).transpose) = coef ρ (X.transpose * mat ρ c) b := by
      rw [frobG_mul_left, ← frobG_transpose, Matrix.transpose_transpose, Matrix.transpose_mul,
        Matrix.transpose_transpose, coef]
    rw [h]; ring
  rw [Finset.sum_congr rfl fun b _ ↦ this b, ← Finset.mul_sum, sum_perpPart_mul_coef hS hd,
    mul_zero]

/-- Auxiliary lemma for `thm:config`(6) and `lem:split` (Single-irrep configurations; Isotypic
splitting). -/
lemma trilin_mixed5 (u w : G → ℝ) (Y : Matrix (Fin d) (Fin d) ℝ) :
    trilin φ (perpPart ρ u) (coef ρ Y) (perpPart ρ w) = 0 := by
  rw [trilin_eq_acb]
  simp only [sum_b_coef hN]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  have : ∀ c, perpPart ρ u a * perpPart ρ w c
        * (lam * frobG Y ((mat ρ a).transpose * mat ρ c))
      = lam * perpPart ρ u a * (perpPart ρ w c * coef ρ (mat ρ a * Y) c) := by
    intro c
    have h : frobG Y ((mat ρ a).transpose * mat ρ c) = coef ρ (mat ρ a * Y) c := by
      rw [frobG_mul_left, Matrix.transpose_transpose, coef]
    rw [h]; ring
  rw [Finset.sum_congr rfl fun c _ ↦ this c, ← Finset.mul_sum, sum_perpPart_mul_coef hS hd,
    mul_zero]

/-- Auxiliary lemma for `thm:config`(6) and `lem:split` (Single-irrep configurations; Isotypic
splitting). -/
lemma trilin_mixed6 (u v : G → ℝ) (Z : Matrix (Fin d) (Fin d) ℝ) :
    trilin φ (perpPart ρ u) (perpPart ρ v) (coef ρ Z) = 0 := by
  rw [trilin_eq_abc]
  simp only [sum_c_coef hN]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  have : ∀ a, perpPart ρ u a * perpPart ρ v b * (lam * frobG Z (mat ρ a * mat ρ b))
      = lam * perpPart ρ v b * (perpPart ρ u a * coef ρ (Z * (mat ρ b).transpose) a) := by
    intro a
    have h : frobG Z (mat ρ a * mat ρ b) = coef ρ (Z * (mat ρ b).transpose) a := by
      rw [frobG_mul_right, coef]
    rw [h]; ring
  rw [Finset.sum_congr rfl fun a _ ↦ this a, ← Finset.mul_sum, sum_perpPart_mul_coef hS hd,
    mul_zero]

/-- **No mixed terms.** If `Σ_g φ(g) ρ(g) = λ·1` (e.g. `φ` a class function, Schur's lemma
`SchurOrthogonal.sum_classFun_smul`), then
`trilin φ u v w = λ (n/d)² ⟨X(u), X(w) X(v)ᵀ⟩_F + trilin φ u_⟂ v_⟂ w_⟂`. (Used for `thm:config`(6)
and `lem:split` (Single-irrep configurations; Isotypic splitting).) -/
theorem trilin_decomp (u v w : G → ℝ) :
    trilin φ u v w = lam * ((Fintype.card G : ℝ) / d) ^ 2
        * frobG (fcoef ρ u) (fcoef ρ w * (fcoef ρ v).transpose)
      + trilin φ (perpPart ρ u) (perpPart ρ v) (perpPart ρ w) := by
  have hsplit : ∀ f : G → ℝ, f = perpPart ρ f + coef ρ (fcoef ρ f) := fun f ↦
    funext fun g ↦ eq_perpPart_add ρ f g
  conv_lhs => rw [hsplit u, hsplit v, hsplit w]
  simp only [trilin_add_left, trilin_add_mid, trilin_add_right, trilin_mixed1 hS hd hN,
    trilin_mixed2 hS hd hN, trilin_mixed3 hS hd hN, trilin_mixed4 hS hd hN,
    trilin_mixed5 hS hd hN, trilin_mixed6 hS hd hN, trilin_coef hS hd hN]
  ring

end Trilin

end General
end O56
end MAIS05
