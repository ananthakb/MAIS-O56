module

public import MAIS05Research.O56Refute.Expansion
public import MAIS05Research.O56Refute.General.Rep

/-!
# Beyond `S₃`, part 2: templates and the isotypic splitting (`lem:split`)

Paper: `paper/o56.tex`, Appendix F, `lem:templates` (b) and `lem:split` ("Isotypic splitting").

* `trilin φ u v w = Σ_{a,b,c} φ(abc⁻¹) u(a) v(b) w(c)`; for `φ = χ̄` this is the paper's
  `Λ_χ(u,v,w)` (`trilinC`, complex version: `Λ_χ(u,v,w) = Σ u(a)v(b)w(c) conj χ(abc⁻¹)`).
* `sum_logit_template` (`lem:templates`(b), for any zero-sum weight `φ`):
  `Σ_{a,b,c} φ(abc⁻¹) f_θ(a,b)(c) = 2 Σ_i trilin φ u_i v_i w_i`.
* `nuS S = |S| δ_e − 1_S`, `activeSet S = 𝒜_S = {(a,b,c) : abc⁻¹ ∈ S}`.
* `sum_activeSet_margin` (`lem:split`, first identity):
  `Σ_{k ∈ 𝒜_S} q_k(θ) = Σ_{a,b,c} ν_S(abc⁻¹) f_θ(a,b)(c)`.
* `sum_activeSet_margin_eq_trilin` (`lem:split`, template form):
  `Σ_{k ∈ 𝒜_S} q_k(θ) = 2 Σ_i trilin ν_S u_i v_i w_i` (no hypothesis on `S`).
* `nuS_coeff`, `nuS_coeff_one`: the coefficient formula `c_χ = (1/n)(|S|χ(e) − Σ_{g∈S} χ̄(g))`
  and `c_1 = 0`.
* `sum_activeSet_margin_expand` (`lem:split`, character form, **conditional**): if
  `ν_S = Σ_{χ ∈ X} c_χ χ` for a finite family `X` of zero-sum functions, then
  `Σ_{𝒜_S} q_k = 2 Σ_{χ ∈ X} c_χ Σ_i Λ_{χ̄}(u_i,v_i,w_i)`. The existence of the expansion of the
  class function `ν_S` in irreducible characters (completeness of characters) is not in Mathlib
  and is a hypothesis here.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

namespace General

variable {G : Type} [Group G] [Fintype G] {m : ℕ}

/-! ## Reindexing and the vanishing of two-variable functions (`lem:templates`(a)) -/

section Reindex

variable {R : Type*} [CommRing R]

lemma sum_mul_inv_c (a b : G) (φ : G → R) : ∑ c : G, φ (a * b * c⁻¹) = ∑ g, φ g :=
  Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft (a * b))) _ _ fun c ↦ by
    simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulLeft]

lemma sum_mul_inv_b (a c : G) (φ : G → R) : ∑ b : G, φ (a * b * c⁻¹) = ∑ g, φ g :=
  Fintype.sum_equiv ((Equiv.mulRight c⁻¹).trans (Equiv.mulLeft a)) _ _ fun b ↦ by
    simp only [Equiv.trans_apply, Equiv.coe_mulRight, Equiv.coe_mulLeft, mul_assoc]

lemma sum_mul_inv_a (b c : G) (φ : G → R) : ∑ a : G, φ (a * b * c⁻¹) = ∑ g, φ g :=
  Fintype.sum_equiv (Equiv.mulRight (b * c⁻¹)) _ _ fun a ↦ by
    simp only [Equiv.coe_mulRight, mul_assoc]

variable {φ : G → R} (hφ : ∑ g, φ g = 0)
include hφ

/-- `lem:templates`(a): a function of `(a,b)` only is orthogonal to `φ(abc⁻¹)`. -/
lemma sum_template_ab (F : G → G → R) : ∑ a, ∑ b, ∑ c, φ (a * b * c⁻¹) * F a b = 0 := by
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  rw [← Finset.sum_mul, sum_mul_inv_c, hφ, zero_mul]

/-- `lem:templates`(a): a function of `(a,c)` only is orthogonal to `φ(abc⁻¹)`. -/
lemma sum_template_ac (F : G → G → R) : ∑ a, ∑ b, ∑ c, φ (a * b * c⁻¹) * F a c = 0 := by
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  rw [← Finset.sum_mul, sum_mul_inv_b, hφ, zero_mul]

/-- `lem:templates`(a): a function of `(b,c)` only is orthogonal to `φ(abc⁻¹)`. -/
lemma sum_template_bc (F : G → G → R) : ∑ a, ∑ b, ∑ c, φ (a * b * c⁻¹) * F b c = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  rw [← Finset.sum_mul, sum_mul_inv_a, hφ, zero_mul]

end Reindex

/-! ## Templates (`lem:templates`(b)) -/

lemma sum_comm4 {ι β : Type*} [Fintype ι] [AddCommMonoid β] (F : G → G → G → ι → β) :
    ∑ a, ∑ b, ∑ c, ∑ i, F a b c i = ∑ i, ∑ a, ∑ b, ∑ c, F a b c i :=
  calc _ = ∑ a, ∑ b, ∑ i, ∑ c, F a b c i :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ b, ∑ c, F a b c i := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The trilinear form `Σ_{a,b,c} φ(abc⁻¹) u(a) v(b) w(c)`. For a real character `χ` this is
`Λ_χ(u,v,w)` of the paper; for `φ = ν_S` it is the neuron's contribution to the Lagrangian. -/
def trilin (φ : G → ℝ) (u v w : G → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, φ (a * b * c⁻¹) * u a * v b * w c

/-- The paper's `Λ_χ(u,v,w) = Σ_{a,b,c} u(a) v(b) w(c) conj χ(abc⁻¹)` for a complex `χ`. -/
def trilinC (χ : G → ℂ) (u v w : G → ℝ) : ℂ :=
  ∑ a, ∑ b, ∑ c, (u a : ℂ) * v b * w c * (starRingEnd ℂ) (χ (a * b * c⁻¹))

/-- The expansion of `Σ φ(abc⁻¹) (u(a)+v(b))² w(c)` into its cross term. -/
lemma sum_neuron_template {R : Type*} [CommRing R] {φ : G → R} (hφ : ∑ g, φ g = 0)
    (U V W : G → R) :
    ∑ a, ∑ b, ∑ c, φ (a * b * c⁻¹) * ((U a + V b) ^ 2 * W c)
      = 2 * ∑ a, ∑ b, ∑ c, φ (a * b * c⁻¹) * U a * V b * W c := by
  have e : ∀ a b c, φ (a * b * c⁻¹) * ((U a + V b) ^ 2 * W c)
      = φ (a * b * c⁻¹) * (U a ^ 2 * W c) + φ (a * b * c⁻¹) * (V b ^ 2 * W c)
        + 2 * (φ (a * b * c⁻¹) * U a * V b * W c) := fun a b c ↦ by ring
  simp only [e, Finset.sum_add_distrib, sum_template_ac hφ (fun a c ↦ U a ^ 2 * W c),
    sum_template_bc hφ (fun b c ↦ V b ^ 2 * W c), zero_add, Finset.mul_sum]

/-- **`lem:templates`(b)** (for an arbitrary real weight `φ` with `Σ_g φ(g) = 0`):
`Σ_{a,b,c} φ(abc⁻¹) f_θ(a,b)(c) = 2 Σ_i trilin φ u_i v_i w_i`. For `φ = χ` a real nontrivial
irreducible character this is `⟨f_θ, ψ_χ⟩ = 2 Σ_i Λ_χ(u_i, v_i, w_i)`. -/
theorem sum_logit_template {φ : G → ℝ} (hφ : ∑ g, φ g = 0) (θ : Param G m) :
    ∑ a, ∑ b, ∑ c, φ (a * b * c⁻¹) * logit .quad θ a b c
      = 2 * ∑ i, trilin φ (u θ i) (v θ i) (w θ i) := by
  have e : ∑ a, ∑ b, ∑ c, φ (a * b * c⁻¹) * logit .quad θ a b c
      = ∑ i, ∑ a, ∑ b, ∑ c, φ (a * b * c⁻¹) * ((u θ i a + v θ i b) ^ 2 * w θ i c) := by
    simp only [logit, Activation.fn_quad, Finset.mul_sum]
    exact sum_comm4 _
  rw [e, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ sum_neuron_template hφ _ _ _

/-- **`lem:templates`(b)**, complex form: for `χ : G → ℂ` with `Σ_g χ(g) = 0`,
`⟨f_θ, ψ_χ⟩ = Σ_{a,b,c} f_θ(a,b)(c) conj χ(abc⁻¹) = 2 Σ_i Λ_χ(u_i, v_i, w_i)`. -/
theorem l2inner_logit_template {χ : G → ℂ} (hχ : ∑ g, χ g = 0) (θ : Param G m) :
    ∑ a, ∑ b, ∑ c, (logit .quad θ a b c : ℂ) * (starRingEnd ℂ) (χ (a * b * c⁻¹))
      = 2 * ∑ i, trilinC χ (u θ i) (v θ i) (w θ i) := by
  have hχ' : ∑ g, (starRingEnd ℂ) (χ g) = 0 := by rw [← map_sum, hχ, map_zero]
  have e : ∑ a, ∑ b, ∑ c, (logit .quad θ a b c : ℂ) * (starRingEnd ℂ) (χ (a * b * c⁻¹))
      = ∑ i, ∑ a, ∑ b, ∑ c, (fun g ↦ (starRingEnd ℂ) (χ g)) (a * b * c⁻¹) *
          (((u θ i a : ℂ) + v θ i b) ^ 2 * w θ i c) := by
    simp only [logit, Activation.fn_quad]
    push_cast
    simp only [Finset.sum_mul]
    rw [sum_comm4]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_neuron_template hχ' _ _ _, trilinC]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ## The active set `𝒜_S` and the weight `ν_S` -/

section Active

variable [DecidableEq G]

/-- `ν_S = |S| δ_e − 1_S`, a function on `G`. -/
def nuS (S : Finset G) (g : G) : ℝ := (if g = 1 then (S.card : ℝ) else 0) - (if g ∈ S then 1 else 0)

/-- `𝒜_S = {(a,b,c) : abc⁻¹ ∈ S}` (as margin indices `((a,b),c)`). -/
def activeSet (S : Finset G) : Finset ((G × G) × G) :=
  Finset.univ.filter fun x ↦ x.1.1 * x.1.2 * x.2⁻¹ ∈ S

lemma mem_activeSet {S : Finset G} {x : (G × G) × G} :
    x ∈ activeSet S ↔ x.1.1 * x.1.2 * x.2⁻¹ ∈ S := by
  simp [activeSet]

/-- `𝒜_S ⊆ 𝒦` when `e ∉ S`. -/
lemma activeSet_subset {S : Finset G} (hS : (1 : G) ∉ S) : activeSet S ⊆ marginSet G := by
  intro x hx
  simp only [marginSet, Finset.mem_filter, Finset.mem_univ, true_and]
  intro hc
  rw [mem_activeSet, hc, mul_inv_cancel] at hx
  exact hS hx

lemma sum_nuS (S : Finset G) : ∑ g, nuS S g = 0 := by
  simp [nuS, Finset.sum_sub_distrib, Finset.sum_ite_eq']

/-- `ν_S` is a class function when `S` is closed under conjugation. -/
lemma nuS_conj {S : Finset G} (hS : ∀ g ∈ S, ∀ h : G, h * g * h⁻¹ ∈ S) (g h : G) :
    nuS S (h * g * h⁻¹) = nuS S g := by
  have h1 : h * g * h⁻¹ = 1 ↔ g = 1 := by simp [mul_inv_eq_one]
  have h2 : h * g * h⁻¹ ∈ S ↔ g ∈ S := by
    refine ⟨fun hg ↦ ?_, fun hg ↦ hS g hg h⟩
    have := hS _ hg h⁻¹
    simpa [mul_assoc] using this
  simp only [nuS, h1, h2]

/-- `Σ_{(a,b,c) ∈ 𝒜_S} (F(a,b,ab) − F(a,b,c)) = Σ_{a,b,c} ν_S(abc⁻¹) F(a,b,c)`. -/
lemma sum_activeSet (S : Finset G) (F : G × G → G → ℝ) :
    ∑ x ∈ activeSet S, (F x.1 (x.1.1 * x.1.2) - F x.1 x.2)
      = ∑ a, ∑ b, ∑ c, nuS S (a * b * c⁻¹) * F (a, b) c := by
  rw [activeSet, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hcount : ∑ c : G, (if a * b * c⁻¹ ∈ S then (1 : ℝ) else 0) = S.card := by
    rw [sum_mul_inv_c a b (fun g ↦ if g ∈ S then (1 : ℝ) else 0)]
    simp
  calc _ = ∑ c : G, ((if a * b * c⁻¹ ∈ S then (1 : ℝ) else 0) * F (a, b) (a * b)
        - (if a * b * c⁻¹ ∈ S then F (a, b) c else 0)) :=
        Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> ring
    _ = S.card * F (a, b) (a * b) - ∑ c : G, (if a * b * c⁻¹ ∈ S then F (a, b) c else 0) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hcount]
    _ = _ := by
        simp only [nuS, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
          mul_inv_eq_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **`lem:split`** (Isotypic splitting), first identity: for every `θ`,
`Σ_{k ∈ 𝒜_S} q_k(θ) = Σ_{a,b,c} ν_S(abc⁻¹) f_θ(a,b)(c)`. -/
theorem sum_activeSet_margin (S : Finset G) (θ : Param G m) :
    ∑ x ∈ activeSet S, margin θ x.1 x.2
      = ∑ a, ∑ b, ∑ c, nuS S (a * b * c⁻¹) * logit .quad θ a b c :=
  sum_activeSet S (fun p c ↦ logit .quad θ p.1 p.2 c)

/-- **`lem:split`** (Isotypic splitting), template form: for every `θ` and every `S`,
`Σ_{k ∈ 𝒜_S} q_k(θ) = 2 Σ_i trilin ν_S u_i v_i w_i`. So the sum of margins over `𝒜_S` is a sum
over neurons of a trilinear form; it does not see the trivial components (`Σ_g ν_S(g) = 0`). -/
theorem sum_activeSet_margin_eq_trilin (S : Finset G) (θ : Param G m) :
    ∑ x ∈ activeSet S, margin θ x.1 x.2 = 2 * ∑ i, trilin (nuS S) (u θ i) (v θ i) (w θ i) := by
  rw [sum_activeSet_margin, sum_logit_template (sum_nuS S)]

/-- The same for the directional derivatives: `Σ_{k ∈ 𝒜_S} Dq_k(θ)[h]` is the `ν_S`-weighted
sum of the first-order logit terms. -/
theorem sum_activeSet_marginD1 (S : Finset G) (θ h : Param G m) :
    ∑ x ∈ activeSet S, marginD1 θ h x.1 x.2
      = ∑ a, ∑ b, ∑ c, nuS S (a * b * c⁻¹) * logitD1 θ h a b c :=
  sum_activeSet S (fun p c ↦ logitD1 θ h p.1 p.2 c)

/-- **`lem:split`**, the coefficient formula: for `χ` with `χ(e)` real (e.g. a character),
`(1/n) Σ_g ν_S(g) conj χ(g) = (1/n)(|S| χ(e) − Σ_{g ∈ S} conj χ(g))`. -/
theorem nuS_coeff (S : Finset G) (χ : G → ℂ) (hχ1 : (starRingEnd ℂ) (χ 1) = χ 1) :
    (1 / (Fintype.card G : ℂ)) * ∑ g, (nuS S g : ℂ) * (starRingEnd ℂ) (χ g)
      = (1 / (Fintype.card G : ℂ)) * (S.card * χ 1 - ∑ g ∈ S, (starRingEnd ℂ) (χ g)) := by
  congr 1
  have e : ∀ g, (nuS S g : ℂ) = (if g = 1 then (S.card : ℂ) else 0) - (if g ∈ S then 1 else 0) :=
    fun g ↦ by simp only [nuS]; split_ifs <;> simp
  simp only [e, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_mem, Finset.univ_inter, hχ1]

/-- **`lem:split`**, `c_1 = 0`: the trivial character has coefficient `0`. -/
theorem nuS_coeff_one (S : Finset G) :
    (1 / (Fintype.card G : ℂ)) * ∑ g, (nuS S g : ℂ) * (starRingEnd ℂ) ((fun _ ↦ 1) g) = 0 := by
  have : ∑ g, (nuS S g : ℂ) = 0 := by exact_mod_cast sum_nuS S
  simp [this]

/-- **`lem:split`**, character form (**conditional on the expansion**): if
`ν_S = Σ_{χ ∈ X} c_χ χ` (as complex functions) for a finite family `X` of functions with
`Σ_g χ(g) = 0` (e.g. nontrivial irreducible characters), then
`Σ_{k ∈ 𝒜_S} q_k(θ) = 2 Σ_{χ ∈ X} c_χ Σ_i Λ_{χ̄}(u_i, v_i, w_i)`.
The paper obtains the expansion from the completeness of irreducible characters for class
functions, which is not available in Mathlib; here it is the hypothesis `hexp`. -/
theorem sum_activeSet_margin_expand (S : Finset G) (X : Finset (G → ℂ)) (c : (G → ℂ) → ℂ)
    (hexp : ∀ g, (nuS S g : ℂ) = ∑ χ ∈ X, c χ * χ g) (hX : ∀ χ ∈ X, ∑ g, χ g = 0)
    (θ : Param G m) :
    ((∑ x ∈ activeSet S, margin θ x.1 x.2 : ℝ) : ℂ)
      = 2 * ∑ χ ∈ X, c χ *
          ∑ i, trilinC (fun g ↦ (starRingEnd ℂ) (χ g)) (u θ i) (v θ i) (w θ i) := by
  rw [sum_activeSet_margin]
  push_cast
  simp only [hexp, Finset.sum_mul]
  have e : ∀ a b c', ∑ χ ∈ X, c χ * χ (a * b * c'⁻¹) * (logit .quad θ a b c' : ℂ)
      = ∑ χ ∈ X, c χ * ((logit .quad θ a b c' : ℂ) *
          (starRingEnd ℂ) ((fun g ↦ (starRingEnd ℂ) (χ g)) (a * b * c'⁻¹))) := by
    intro a b c'
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    simp only [Complex.conj_conj]
    ring
  simp only [e]
  have e2 : ∀ a b, ∑ c', ∑ χ ∈ X, c χ * ((logit .quad θ a b c' : ℂ) *
          (starRingEnd ℂ) ((fun g ↦ (starRingEnd ℂ) (χ g)) (a * b * c'⁻¹)))
      = ∑ χ ∈ X, c χ * ∑ c', ((logit .quad θ a b c' : ℂ) *
          (starRingEnd ℂ) ((fun g ↦ (starRingEnd ℂ) (χ g)) (a * b * c'⁻¹))) := by
    intro a b
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  simp only [e2]
  have e3 : ∀ a, ∑ b, ∑ χ ∈ X, c χ * ∑ c', ((logit .quad θ a b c' : ℂ) *
          (starRingEnd ℂ) ((fun g ↦ (starRingEnd ℂ) (χ g)) (a * b * c'⁻¹)))
      = ∑ χ ∈ X, c χ * ∑ b, ∑ c', ((logit .quad θ a b c' : ℂ) *
          (starRingEnd ℂ) ((fun g ↦ (starRingEnd ℂ) (χ g)) (a * b * c'⁻¹))) := by
    intro a
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  simp only [e3]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun χ hχ ↦ ?_
  have hχ' : ∑ g, (starRingEnd ℂ) (χ g) = 0 := by rw [← map_sum, hX χ hχ, map_zero]
  rw [← Finset.mul_sum, l2inner_logit_template (χ := fun g ↦ (starRingEnd ℂ) (χ g)) hχ' θ]
  ring

end Active

end General

end O56

end MAIS05
