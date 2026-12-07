module

public import MAIS05Research.O56Refute.General.Isotypic

/-!
# `lem:split`, the "In particular" clause: isotypic separation and the trivial components

Paper: `paper/o56.tex`, Appendix F, `lem:split` (*Isotypic splitting*):

> … and therefore `Σ_{k ∈ 𝒜_S} q_k(θ) = 2 Σ_{χ≠1} c_χ Σ_i Λ_χ̄(u_i, v_i, w_i)`. In particular the
> Lagrangian `F = μ₀ Σ_{𝒜_S} q_k` is a sum over neurons and over classes of trilinear forms, each
> depending only on the components of `(u_i, v_i, w_i)` in one isotypic subspace `V_{[χ]}`; it
> does not depend on the trivial components.

The character expansion `ν_S = Σ_χ c_χ χ` needs the completeness of irreducible characters, which
is not in Mathlib; the expansion form is `sum_activeSet_margin_expand` (`General/Split.lean`, with
the expansion as hypothesis). The "In particular" clause is formalized here **without** that
expansion:

* `sum_activeSet_margin_eq_trilin` (existing): `Σ_{𝒜_S} q_k = 2 Σ_i trilin ν_S (u_i, v_i, w_i)`,
  a sum over neurons of trilinear forms;
* `lem_split_trivial`: `Σ_{𝒜_S} q_k` (hence `F`) does not depend on the trivial components:
  adding constants to any `u_i, v_i, w_i` does not change it (any `S`);
* `lem_split_rho`: for every orthogonal representation `ρ` of real type (`SchurOrthogonal ρ`) and
  every conjugation-closed `S`, the `V_{[ρ]}`-components and the `V_{[ρ]}^⟂`-components of each
  neuron do not interact:
  `Σ_{𝒜_S} q_k(θ) = 2 Σ_i (λ_S (n/d)² ⟨X_i, Z_i Y_iᵀ⟩_F + trilin ν_S (u_i^⟂, v_i^⟂, w_i^⟂))`, with
  `X_i, Y_i, Z_i` the `V_{[ρ]}`-coordinates of `u_i, v_i, w_i` and `λ_S = Σ_g ν_S(g) χ(g)/d`;
* `trilin_chi_eq`: the `[ρ]`-template `Λ_χ(u, v, w) = trilin χ u v w` depends only on the
  `V_{[ρ]}`-components: it equals `(n/d)³ ⟨X, Z Yᵀ⟩_F` (`eq:Tmatrix`).

Difference from the paper: the separation is proved one real-type irreducible `ρ` at a time.
Since `trilin_decomp` (`General/Isotypic.lean`) holds for arbitrary `u, v, w`, it can be applied
again to the `V_{[ρ]}^⟂`-remainder with a second real-type `ρ'`, and so on; for finitely many
pairwise inequivalent real-type `ρ₁, …, ρ_r` this splits off one term per `V_{[ρ_k]}` and leaves a
remainder `trilin ν_S` of the components orthogonal to all `V_{[ρ_k]}` (this iteration is not
stated as a theorem here). It does **not** give the paper's full statement, that `F` is a sum of
terms each depending on one isotypic component with no other remainder: that requires the
remainder after all nontrivial classes to consist of the trivial components only (handled by
`lem_split_trivial`), i.e. the **completeness of the isotypic decomposition**
`ℝ^G = ⊕_{[χ]} V_{[χ]}` (`Σ_χ d_χ² = n`). Completeness is not in Mathlib and is not formalized;
it is the same missing ingredient as for the character expansion (`hexp` in
`General/Split.lean`). Classes of complex or quaternionic type are not covered either.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

namespace General

variable {G : Type} [Group G] [Fintype G] {d m : ℕ}

/-! ## The trivial components -/

section Trivial

variable {φ : G → ℝ} (hφ : ∑ g, φ g = 0)
include hφ

/-- Auxiliary lemma for `lem:split` (Isotypic splitting). -/
lemma trilin_const_left (c : ℝ) (v w : G → ℝ) : trilin φ (fun _ ↦ c) v w = 0 := by
  rw [trilin_eq_bca]
  refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c' _ ↦ ?_
  rw [← Finset.sum_mul, sum_mul_inv_a, hφ, zero_mul, mul_zero]

/-- Auxiliary lemma for `lem:split` (Isotypic splitting). -/
lemma trilin_const_mid (c : ℝ) (u w : G → ℝ) : trilin φ u (fun _ ↦ c) w = 0 := by
  rw [trilin_eq_acb]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun c' _ ↦ ?_
  rw [← Finset.sum_mul, sum_mul_inv_b, hφ, zero_mul, mul_zero]

/-- Auxiliary lemma for `lem:split` (Isotypic splitting). -/
lemma trilin_const_right (c : ℝ) (u v : G → ℝ) : trilin φ u v (fun _ ↦ c) = 0 := by
  rw [trilin_eq_abc]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  rw [← Finset.sum_mul, sum_mul_inv_c, hφ, zero_mul, mul_zero]

/-- A zero-sum trilinear form does not see the trivial components. (Used for `lem:split` (Isotypic
splitting).) -/
lemma trilin_add_const (u v w : G → ℝ) (a b c : ℝ) :
    trilin φ (u + fun _ ↦ a) (v + fun _ ↦ b) (w + fun _ ↦ c) = trilin φ u v w := by
  simp only [trilin_add_left, trilin_add_mid, trilin_add_right, trilin_const_left hφ,
    trilin_const_mid hφ, trilin_const_right hφ]
  ring

end Trivial

/-- **`lem:split`, "it does not depend on the trivial components"**: if `θ'` differs from `θ` only
by constants in the components (`u'_i = u_i + a_i`, `v'_i = v_i + b_i`, `w'_i = w_i + c_i`), then
`Σ_{k ∈ 𝒜_S} q_k(θ') = Σ_{k ∈ 𝒜_S} q_k(θ)`, for every `S`. -/
theorem lem_split_trivial [DecidableEq G] (S : Finset G) (θ θ' : Param G m) (a b c : Fin m → ℝ)
    (hu : ∀ i x, u θ' i x = u θ i x + a i) (hv : ∀ i x, v θ' i x = v θ i x + b i)
    (hw : ∀ i x, w θ' i x = w θ i x + c i) :
    ∑ k ∈ activeSet S, margin θ' k.1 k.2 = ∑ k ∈ activeSet S, margin θ k.1 k.2 := by
  rw [sum_activeSet_margin_eq_trilin, sum_activeSet_margin_eq_trilin]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have eu : u θ' i = u θ i + fun _ ↦ a i := funext fun x ↦ hu i x
  have ev : v θ' i = v θ i + fun _ ↦ b i := funext fun x ↦ hv i x
  have ew : w θ' i = w θ i + fun _ ↦ c i := funext fun x ↦ hw i x
  rw [eu, ev, ew, trilin_add_const (sum_nuS S)]

/-! ## Separation of `V_{[ρ]}` from its complement -/

variable {ρ : OrthRep G d} (hS : SchurOrthogonal ρ) (hd : 0 < d)
include hS hd

/-- **`lem:split`, isotypic separation for a real-type `ρ`**: for conjugation-closed `S`, the
`V_{[ρ]}`-components of each neuron enter `Σ_{𝒜_S} q_k` only through the trilinear term
`λ_S (n/d)² ⟨X_i, Z_i Y_iᵀ⟩_F` and do not interact with the `V_{[ρ]}^⟂`-components. -/
theorem lem_split_rho [DecidableEq G] {S : Finset G} (hSc : ∀ g ∈ S, ∀ h : G, h * g * h⁻¹ ∈ S)
    (θ : Param G m) :
    ∑ k ∈ activeSet S, margin θ k.1 k.2
      = 2 * ∑ i, ((∑ g, nuS S g * chi ρ g) / d * ((Fintype.card G : ℝ) / d) ^ 2
          * frobG (fcoef ρ (u θ i)) (fcoef ρ (w θ i) * (fcoef ρ (v θ i)).transpose)
        + trilin (nuS S) (perpPart ρ (u θ i)) (perpPart ρ (v θ i)) (perpPart ρ (w θ i))) := by
  rw [sum_activeSet_margin_eq_trilin]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦
    trilin_decomp hS hd (hS.sum_classFun_smul (nuS S) (nuS_conj hSc)) _ _ _

/-- **`lem:split`, the `[ρ]`-template sees only `V_{[ρ]}`** (`eq:Tmatrix`):
`Λ_χ(u, v, w) = (n/d)³ ⟨X, Z Yᵀ⟩_F` with `X, Y, Z` the `V_{[ρ]}`-coordinates of `u, v, w`. -/
theorem trilin_chi_eq (u v w : G → ℝ) :
    trilin (chi ρ) u v w
      = ((Fintype.card G : ℝ) / d) ^ 3 * frobG (fcoef ρ u) (fcoef ρ w * (fcoef ρ v).transpose) := by
  have hN := hS.sum_classFun_smul (chi ρ) (fun g h ↦ chi_conj ρ g h)
  have hsq : ∑ g, chi ρ g * chi ρ g = Fintype.card G := by simpa [sq] using hS.sum_chi_sq hd
  rw [hsq] at hN
  rw [trilin_decomp hS hd hN]
  have hzero : trilin (chi ρ) (perpPart ρ u) (perpPart ρ v) (perpPart ρ w) = 0 := by
    rw [trilin_eq_bca]
    refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    have e : ∀ a, chi ρ (a * b * c⁻¹) * perpPart ρ u a
        = perpPart ρ u a * coef ρ (mat ρ (b * c⁻¹)).transpose a := by
      intro a
      rw [mul_assoc, chi, mat_mul, coef, frobG_eq_trace, Matrix.transpose_transpose,
        Matrix.trace_mul_comm]
      ring
    rw [Finset.sum_congr rfl fun a _ ↦ e a, sum_perpPart_mul_coef hS hd, mul_zero]
  rw [hzero, add_zero]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp

end General

end O56

end MAIS05
