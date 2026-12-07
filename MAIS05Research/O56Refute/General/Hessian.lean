module

public import MAIS05Research.O56Refute.General.Config

/-!
# Beyond `S₃`, part 8: the Hessian off the chosen representation (`cor:2I`) and the scaling
eigenvector (an ingredient of `prop:Hgen`)

Paper: `paper/o56.tex`, Appendix F, `cor:2I` ("H = 2I off the chosen representation") and §9
`prop:Hgen` ("Hessian spectrum").

* `logitH θ h k = ∇²f_θ[h,k]` (exact: `f` is a cubic form; `logitH_self`: `logitH θ h h = 2 D₂`),
  `marginH`, and `lagHess μ₀ A θ h k = hᵀ H(θ) k = 2⟪h,k⟫ − μ₀ Σ_{k ∈ A} ∇²q_k(θ)[h,k]`.
* `cor_2I` (`cor:2I`): if every `u_i, v_i, w_i` of `θ` lies in `V_{[ρ]} = {u_X}` and every
  component of `h` is orthogonal to `V_{[ρ]}` (`PerpVrho`), then for every `k`,
  `Σ_{𝒜_S} ∇²q(θ)[h,k] = 0`, so `hᵀ H(θ) k = 2⟪h,k⟫` (`cor_2I_hess`): `H = 2I` outside
  `V_{[ρ]}³` and `H` does not couple `V_{[ρ]}³` to its complement.
  `lagHess_offdiag`: `H` is block diagonal over neurons (for any `θ`).
  `cor_2I_grad`: the gradient of `Σ_i trilin φ(u_i,v_i,w_i)` vanishes at such `θ` for every class
  function `φ` orthogonal to `χ` ("the gradient of every term of `F` with `[χ] ≠ [ρ]` vanishes").
* `hess_neuron_config` (`prop:Hgen`, the `−2` eigenvalue): at `θ(𝓕)`, each neuron `θ_i` (its
  scaling direction) satisfies `H(θ) θ_i = −2 θ_i`.

The full statement of `prop:Hgen` (block spectrum, danger space, mass transfers) is formalized in
`General/HessianSpectrum.lean` and `General/HessianBlock.lean` (`prop_Hgen_block`,
`lagHess_eq_inner_hessVec`, …), which use the definitions of this file.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

namespace General

variable {G : Type} [Group G] [Fintype G] {d m : ℕ}

/-! ## The second derivative of the logits and the Hessian of the Lagrangian -/

/-- The symmetric bilinear second derivative `∇²f_θ(a,b)(c)[h,k]`. -/
def logitH (θ h k : Param G m) (a b c : G) : ℝ :=
  ∑ i, (2 * (u h i a + v h i b) * (u k i a + v k i b) * w θ i c
    + 2 * (u θ i a + v θ i b) * (u h i a + v h i b) * w k i c
    + 2 * (u θ i a + v θ i b) * (u k i a + v k i b) * w h i c)

/-- `∇²q_{(a,b),c}(θ)[h,k]`. -/
def marginH (θ h k : Param G m) (p : G × G) (c : G) : ℝ :=
  logitH θ h k p.1 p.2 (p.1 * p.2) - logitH θ h k p.1 p.2 c

/-- The Hessian of the Lagrangian, `hᵀ H(θ) k` with `H(θ) = 2I − μ₀ Σ_{k ∈ A} ∇²q_k(θ)`. -/
def lagHess (μ₀ : ℝ) (A : Finset ((G × G) × G)) (θ h k : Param G m) : ℝ :=
  2 * inner ℝ h k - μ₀ * ∑ x ∈ A, marginH θ h k x.1 x.2

/-- `logitH` is the second derivative: `∇²f_θ[h,h] = 2 D₂f_θ[h]`, where `D₂` is the quadratic term
of the exact expansion `logit_add`. -/
lemma logitH_self (θ h : Param G m) (a b c : G) :
    logitH θ h h a b c = 2 * logitD2 θ h a b c := by
  simp only [logitH, logitD2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `H` is block diagonal over neurons: if `h` lives on neuron `i` and `k` on neuron `j ≠ i`,
`hᵀ H k = 0`. -/
lemma lagHess_offdiag (μ₀ : ℝ) (A : Finset ((G × G) × G)) (θ h k : Param G m) {i j : Fin m}
    (hij : i ≠ j) (hh : ∀ x : Fin m × Fin 3 × G, x.1 ≠ i → h x = 0)
    (hk : ∀ x : Fin m × Fin 3 × G, x.1 ≠ j → k x = 0) :
    lagHess μ₀ A θ h k = 0 := by
  have hzero : ∀ l, (u h l = 0 ∧ v h l = 0 ∧ w h l = 0) ∨ (u k l = 0 ∧ v k l = 0 ∧ w k l = 0) := by
    intro l
    by_cases hl : l = i
    · subst hl
      right; refine ⟨funext fun a ↦ hk _ hij, funext fun a ↦ hk _ hij, funext fun a ↦ hk _ hij⟩
    · left; refine ⟨funext fun a ↦ hh _ hl, funext fun a ↦ hh _ hl, funext fun a ↦ hh _ hl⟩
  have hH : ∀ a b c, logitH θ h k a b c = 0 := by
    intro a b c
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rcases hzero l with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp [h1, h2, h3]
  have hinner : inner ℝ h k = 0 := by
    rw [inner_param_eq]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rcases hzero l with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp [h1, h2, h3]
  simp [lagHess, marginH, hH, hinner]

/-! ## `V_{[ρ]}` and its orthogonal complement -/

/-- `f ∈ V_{[ρ]}`: `f = u_X` for some `X ∈ M_d(ℝ)`. -/
def InVrho (ρ : OrthRep G d) (f : G → ℝ) : Prop := ∃ X, f = coef ρ X

/-- `f ⊥ V_{[ρ]}`: `Σ_g f(g) ρ(g) = 0`, i.e. `f` is orthogonal to every matrix coefficient
(`Σ_g f(g) u_X(g) = ⟨X, Σ_g f(g)ρ(g)⟩_F = 0` for all `X`). -/
def PerpVrho (ρ : OrthRep G d) (f : G → ℝ) : Prop := ∑ g, f g • mat ρ g = 0

section Vanishing

variable {ρ : OrthRep G d} {f : G → ℝ} (hf : PerpVrho ρ f)
include hf

lemma perp_L1 (Z B : Matrix (Fin d) (Fin d) ℝ) : ∑ a, f a * frobG Z (mat ρ a * B) = 0 := by
  rw [sum_mul_frobG_right, hf, Matrix.zero_mul]; simp [frobG]

lemma perp_L2 (Z A : Matrix (Fin d) (Fin d) ℝ) : ∑ b, f b * frobG Z (A * mat ρ b) = 0 := by
  rw [sum_mul_frobG_left, hf, Matrix.mul_zero]; simp [frobG]

lemma perp_L3 (X A : Matrix (Fin d) (Fin d) ℝ) :
    ∑ b, f b * frobG X (A * (mat ρ b).transpose) = 0 := by
  have : ∀ b, frobG X (A * (mat ρ b).transpose) = frobG A (X * mat ρ b) := fun b ↦ by
    rw [frobG_mul_right, Matrix.transpose_transpose, frobG_comm]
  simp only [this]
  exact perp_L2 hf A X

lemma perp_L5 (Y B : Matrix (Fin d) (Fin d) ℝ) :
    ∑ a, f a * frobG Y ((mat ρ a).transpose * B) = 0 := by
  have : ∀ a, frobG Y ((mat ρ a).transpose * B) = frobG B (mat ρ a * Y) := fun a ↦ by
    rw [frobG_mul_left, Matrix.transpose_transpose, frobG_comm]
  simp only [this]
  exact perp_L1 hf B Y

end Vanishing

lemma sum_b_reindex {R : Type*} [AddCommMonoid R] (a c : G) (F : G → G → R) :
    ∑ b, F (a * b * c⁻¹) b = ∑ g, F g (a⁻¹ * g * c) :=
  Fintype.sum_equiv ((Equiv.mulLeft a).trans (Equiv.mulRight c⁻¹)) _ _ fun b ↦ by
    simp only [Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.coe_mulRight]
    congr 1; group

/-- `Σ_b φ(abc⁻¹) u_Y(b) = λ ⟨Y, ρ(a)ᵀρ(c)⟩_F` when `Σ_g φ(g) ρ(g) = λ·1`. -/
lemma sum_b_coef {ρ : OrthRep G d} {φ : G → ℝ} {lam : ℝ}
    (hN : ∑ g, φ g • mat ρ g = lam • (1 : Matrix (Fin d) (Fin d) ℝ))
    (a c : G) (Y : Matrix (Fin d) (Fin d) ℝ) :
    ∑ b, φ (a * b * c⁻¹) * coef ρ Y b = lam * frobG Y ((mat ρ a).transpose * mat ρ c) := by
  rw [sum_b_reindex a c (fun g b ↦ φ g * coef ρ Y b)]
  have : ∀ g, φ g * coef ρ Y (a⁻¹ * g * c)
      = frobG Y ((mat ρ a).transpose * (φ g • mat ρ g) * mat ρ c) := by
    intro g
    rw [Matrix.mul_smul, Matrix.smul_mul, frobG_smul, coef, mat_mul, mat_mul, mat_inv]
  rw [Finset.sum_congr rfl fun g _ ↦ this g, ← frobG_sum, ← Finset.sum_mul, ← Finset.mul_sum, hN,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, frobG_smul]

lemma trilin_ab_c (φ A B W : G → ℝ) :
    trilin φ A B W = ∑ a, ∑ b, A a * B b * ∑ c, φ (a * b * c⁻¹) * W c := by
  simp only [trilin, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

lemma trilin_bc_a (φ U B C : G → ℝ) :
    trilin φ U B C = ∑ b, ∑ c, B b * C c * ∑ a, φ (a * b * c⁻¹) * U a := by
  simp only [trilin, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

lemma trilin_ac_b (φ A V C : G → ℝ) :
    trilin φ A V C = ∑ a, ∑ c, A a * C c * ∑ b, φ (a * b * c⁻¹) * V b := by
  simp only [trilin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The second-order term of one neuron against a zero-sum weight: six cross terms survive. -/
lemma sum_neuron_H {φ : G → ℝ} (hφ : ∑ g, φ g = 0) (U V W Hu Hv Hw Ku Kv Kw : G → ℝ) :
    ∑ a, ∑ b, ∑ c, φ (a * b * c⁻¹) *
        (2 * (Hu a + Hv b) * (Ku a + Kv b) * W c + 2 * (U a + V b) * (Hu a + Hv b) * Kw c
          + 2 * (U a + V b) * (Ku a + Kv b) * Hw c)
      = 2 * (trilin φ Hu Kv W + trilin φ Ku Hv W + trilin φ U Hv Kw + trilin φ Hu V Kw
          + trilin φ U Kv Hw + trilin φ Ku V Hw) := by
  have e : ∀ a b c, φ (a * b * c⁻¹) *
        (2 * (Hu a + Hv b) * (Ku a + Kv b) * W c + 2 * (U a + V b) * (Hu a + Hv b) * Kw c
          + 2 * (U a + V b) * (Ku a + Kv b) * Hw c)
      = φ (a * b * c⁻¹) * (2 * Hu a * Ku a * W c + 2 * U a * Hu a * Kw c + 2 * U a * Ku a * Hw c)
        + φ (a * b * c⁻¹) * (2 * Hv b * Kv b * W c + 2 * V b * Hv b * Kw c + 2 * V b * Kv b * Hw c)
        + 2 * (φ (a * b * c⁻¹) * Hu a * Kv b * W c + φ (a * b * c⁻¹) * Ku a * Hv b * W c
          + φ (a * b * c⁻¹) * U a * Hv b * Kw c + φ (a * b * c⁻¹) * Hu a * V b * Kw c
          + φ (a * b * c⁻¹) * U a * Kv b * Hw c + φ (a * b * c⁻¹) * Ku a * V b * Hw c) :=
    fun a b c ↦ by ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_template_ac hφ (fun a c ↦ 2 * Hu a * Ku a * W c + 2 * U a * Hu a * Kw c
      + 2 * U a * Ku a * Hw c),
    sum_template_bc hφ (fun b c ↦ 2 * Hv b * Kv b * W c + 2 * V b * Hv b * Kw c
      + 2 * V b * Kv b * Hw c), zero_add, trilin]

/-- `Σ_{𝒜_S} ∇²q(θ)[h,k]` as a sum over neurons. -/
lemma sum_activeSet_marginH [DecidableEq G] (S : Finset G) (θ h k : Param G m) :
    ∑ x ∈ activeSet S, marginH θ h k x.1 x.2
      = ∑ i, 2 * (trilin (nuS S) (u h i) (v k i) (w θ i) + trilin (nuS S) (u k i) (v h i) (w θ i)
          + trilin (nuS S) (u θ i) (v h i) (w k i) + trilin (nuS S) (u h i) (v θ i) (w k i)
          + trilin (nuS S) (u θ i) (v k i) (w h i) + trilin (nuS S) (u k i) (v θ i) (w h i)) := by
  have h1 : ∑ x ∈ activeSet S, marginH θ h k x.1 x.2
      = ∑ a, ∑ b, ∑ c, nuS S (a * b * c⁻¹) * logitH θ h k a b c :=
    sum_activeSet S (fun p c ↦ logitH θ h k p.1 p.2 c)
  rw [h1]
  simp only [logitH, Finset.mul_sum]
  rw [sum_comm4]
  exact Finset.sum_congr rfl fun i _ ↦ sum_neuron_H (sum_nuS S) _ _ _ _ _ _ _ _ _

/-! ## `cor:2I` -/

section Cor2I

variable [DecidableEq G] {ρ : OrthRep G d}

/-- **`cor:2I`** ("H = 2I off the chosen representation"), core identity. Let `S` be closed under
conjugation, let every `u_i, v_i, w_i` of `θ` lie in `V_{[ρ]}`, and let every component of `h` be
orthogonal to `V_{[ρ]}`. Then `Σ_{k ∈ 𝒜_S} ∇²q_k(θ)[h, k'] = 0` for every `k'`. -/
theorem cor_2I (hS : SchurOrthogonal ρ) (S : Finset G) (hSc : ∀ g ∈ S, ∀ h : G, h * g * h⁻¹ ∈ S)
    {θ : Param G m} (hθ : ∀ i, InVrho ρ (u θ i) ∧ InVrho ρ (v θ i) ∧ InVrho ρ (w θ i))
    {h : Param G m} (hh : ∀ i, PerpVrho ρ (u h i) ∧ PerpVrho ρ (v h i) ∧ PerpVrho ρ (w h i))
    (k : Param G m) :
    ∑ x ∈ activeSet S, marginH θ h k x.1 x.2 = 0 := by
  set lam : ℝ := (∑ g, nuS S g * chi ρ g) / d
  have hN : ∑ g, nuS S g • mat ρ g = lam • (1 : Matrix (Fin d) (Fin d) ℝ) :=
    hS.sum_classFun_smul (nuS S) (nuS_conj hSc)
  rw [sum_activeSet_marginH]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  obtain ⟨⟨X, hX⟩, ⟨Y, hY⟩, ⟨Z, hZ⟩⟩ := hθ i
  obtain ⟨hu, hv, hw⟩ := hh i
  have T1 : trilin (nuS S) (u h i) (v k i) (w θ i) = 0 := by
    rw [trilin_ab_c, hZ, Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp only [sum_c_coef hN]
    have := perp_L1 hu Z (mat ρ b)
    calc _ = v k i b * lam * ∑ a, u h i a * frobG Z (mat ρ a * mat ρ b) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [this, mul_zero]
  have T2 : trilin (nuS S) (u k i) (v h i) (w θ i) = 0 := by
    rw [trilin_ab_c, hZ]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    simp only [sum_c_coef hN]
    have := perp_L2 hv Z (mat ρ a)
    calc _ = u k i a * lam * ∑ b, v h i b * frobG Z (mat ρ a * mat ρ b) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [this, mul_zero]
  have T3 : trilin (nuS S) (u θ i) (v h i) (w k i) = 0 := by
    rw [trilin_bc_a, hX, Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    simp only [sum_a_coef hN]
    have := perp_L3 hv X (mat ρ c)
    calc _ = w k i c * lam * ∑ b, v h i b * frobG X (mat ρ c * (mat ρ b).transpose) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [this, mul_zero]
  have T4 : trilin (nuS S) (u h i) (v θ i) (w k i) = 0 := by
    rw [trilin_ac_b, hY, Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    simp only [sum_b_coef hN]
    have := perp_L5 hu Y (mat ρ c)
    calc _ = w k i c * lam * ∑ a, u h i a * frobG Y ((mat ρ a).transpose * mat ρ c) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [this, mul_zero]
  have T5 : trilin (nuS S) (u θ i) (v k i) (w h i) = 0 := by
    rw [trilin_bc_a, hX]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp only [sum_a_coef hN]
    have := perp_L1 hw X ((mat ρ b).transpose)
    calc _ = v k i b * lam * ∑ c, w h i c * frobG X (mat ρ c * (mat ρ b).transpose) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [this, mul_zero]
  have T6 : trilin (nuS S) (u k i) (v θ i) (w h i) = 0 := by
    rw [trilin_ac_b, hY]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    simp only [sum_b_coef hN]
    have := perp_L2 hw Y ((mat ρ a).transpose)
    calc _ = u k i a * lam * ∑ c, w h i c * frobG Y ((mat ρ a).transpose * mat ρ c) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [this, mul_zero]
  rw [T1, T2, T3, T4, T5, T6]; ring

/-- **`cor:2I`**: under the hypotheses of `cor_2I`, `hᵀ H(θ) k = 2⟪h, k⟫` for every `k` and every
multiplier `μ₀`: `H = 2I` on the coordinates outside `V_{[ρ]}³`, and `H` does not couple
`V_{[ρ]}³` to its complement. -/
theorem cor_2I_hess (hS : SchurOrthogonal ρ) (S : Finset G)
    (hSc : ∀ g ∈ S, ∀ h : G, h * g * h⁻¹ ∈ S) (μ₀ : ℝ)
    {θ : Param G m} (hθ : ∀ i, InVrho ρ (u θ i) ∧ InVrho ρ (v θ i) ∧ InVrho ρ (w θ i))
    {h : Param G m} (hh : ∀ i, PerpVrho ρ (u h i) ∧ PerpVrho ρ (v h i) ∧ PerpVrho ρ (w h i))
    (k : Param G m) :
    lagHess μ₀ (activeSet S) θ h k = 2 * inner ℝ h k := by
  rw [lagHess, cor_2I hS S hSc hθ hh k, mul_zero, sub_zero]

/-- **`cor:2I`**, gradient part: for every class function `φ` with `Σ_g φ(g) χ(g) = 0` (e.g. a real
combination of characters of irreducible representations other than `ρ`), the gradient of
`Σ_i trilin φ(u_i, v_i, w_i)` vanishes at every `θ` with all components in `V_{[ρ]}`. -/
theorem cor_2I_grad (hS : SchurOrthogonal ρ) (φ : G → ℝ) (hφ : ∀ g h, φ (h * g * h⁻¹) = φ g)
    (horth : ∑ g, φ g * chi ρ g = 0)
    {θ : Param G m} (hθ : ∀ i, InVrho ρ (u θ i) ∧ InVrho ρ (v θ i) ∧ InVrho ρ (w θ i))
    (h : Param G m) :
    ∑ i, (trilin φ (u h i) (v θ i) (w θ i) + trilin φ (u θ i) (v h i) (w θ i)
      + trilin φ (u θ i) (v θ i) (w h i)) = 0 := by
  have hN : ∑ g, φ g • mat ρ g = (0 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [hS.sum_classFun_smul φ hφ, horth, zero_div]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  obtain ⟨⟨X, hX⟩, ⟨Y, hY⟩, ⟨Z, hZ⟩⟩ := hθ i
  rw [trilin_eq_u, trilin_eq_v, trilin_eq_w, hX, hY, hZ]
  simp [sum_bc_coef hS hN, sum_ac_coef hS hN, sum_ab_coef hS hN]

end Cor2I

/-! ## `prop:Hgen`: the neuron is a `−2` eigenvector -/

/-- The neuron `θ_i`: `θ` on neuron `i`, `0` on the others. -/
def neuronPart (θ : Param G m) (i : Fin m) : Param G m :=
  WithLp.toLp 2 fun x ↦ if x.1 = i then θ x else 0

lemma u_neuronPart (θ : Param G m) (i j : Fin m) (a : G) :
    u (neuronPart θ i) j a = if j = i then u θ i a else 0 := by
  simp only [u, neuronPart]; split_ifs with h <;> simp [h]

lemma v_neuronPart (θ : Param G m) (i j : Fin m) (a : G) :
    v (neuronPart θ i) j a = if j = i then v θ i a else 0 := by
  simp only [v, neuronPart]; split_ifs with h <;> simp [h]

lemma w_neuronPart (θ : Param G m) (i j : Fin m) (a : G) :
    w (neuronPart θ i) j a = if j = i then w θ i a else 0 := by
  simp only [w, neuronPart]; split_ifs with h <;> simp [h]

section Config

variable [DecidableEq G] [Nontrivial G] {ρ : OrthRep G d} {ι : Type*} [Fintype ι] [Nonempty ι]
  {κ : ℝ} {p r : ι → Fin d → ℝ} {q : ι → Fin d → Fin d → ℝ} {e : Fin m ≃ ι × Fin d}

/-- **`prop:Hgen`** (the `−2` eigenvalue: "the `−2`-eigenvector is the neuron itself"): at
`θ = θ(𝓕)`, with `μ₀` and `𝒜` of `thm:config`, every neuron `θ_i` satisfies
`θ_iᵀ H(θ) k = −2 ⟪θ_i, k⟫` for all `k`, i.e. `H(θ) θ_i = −2 θ_i`. -/
theorem hess_neuron_config (hS : SchurOrthogonal ρ) (hinj : Function.Injective ρ) (hd : 0 < d)
    (hF : BalancedRankOneFrame p r)
    (hq : ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0)
    (hκ : κ ^ 3 = (d : ℝ) ^ 2 / (2 * Fintype.card ι * ((d : ℝ) - chiMax ρ))) (i : Fin m)
    (k : Param G m) :
    lagHess (mu0 ρ κ) (activeSet (Smax ρ)) (config ρ κ p r q e)
        (neuronPart (config ρ κ p r q e) i) k
      = -2 * inner ℝ (neuronPart (config ρ κ p r q e) i) k := by
  set θ := config ρ κ p r q e with hθ
  have hκ0 := kappa_pos hinj hd hκ
  have hlt := chiMax_lt ρ hinj
  have hSc : (0 : ℝ) < (Smax ρ).card := by exact_mod_cast (Smax_nonempty ρ).card_pos
  have hn : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdc : (0 : ℝ) < (d : ℝ) - chiMax ρ := by linarith
  -- `logitH θ θ_i k = 2 × (first-order term of neuron i in direction k)`
  have hH : ∀ a b c, logitH θ (neuronPart θ i) k a b c
      = 2 * (2 * (u θ i a + v θ i b) * (u k i a + v k i b) * w θ i c
          + (u θ i a + v θ i b) ^ 2 * w k i c) := by
    intro a b c
    rw [logitH, Finset.sum_eq_single i]
    · simp only [u_neuronPart, v_neuronPart, w_neuronPart]; simp only [↓reduceIte]; ring
    · intro j _ hj
      simp [u_neuronPart, v_neuronPart, w_neuronPart, hj]
    · simp
  have hsum : ∑ x ∈ activeSet (Smax ρ), marginH θ (neuronPart θ i) k x.1 x.2
      = 2 * (2 * ((∑ g, nuS (Smax ρ) g * chi ρ g) / d * ((Fintype.card G : ℝ) / d) * κ)
          * (∑ a, u θ i a * u k i a + ∑ b, v θ i b * v k i b + ∑ c, w θ i c * w k i c)) := by
    have h1 : ∑ x ∈ activeSet (Smax ρ), marginH θ (neuronPart θ i) k x.1 x.2
        = ∑ a, ∑ b, ∑ c, nuS (Smax ρ) (a * b * c⁻¹) * logitH θ (neuronPart θ i) k a b c :=
      sum_activeSet (Smax ρ) (fun p c ↦ logitH θ (neuronPart θ i) k p.1 p.2 c)
    rw [h1]
    simp only [hH]
    rw [← neuron_D1_config hS hF hq (Smax ρ) (Smax_conj ρ) i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  have hinner : inner ℝ (neuronPart θ i) k
      = ∑ a, u θ i a * u k i a + ∑ b, v θ i b * v k i b + ∑ c, w θ i c * w k i c := by
    rw [inner_param_eq, Finset.sum_eq_single i]
    · simp only [u_neuronPart, v_neuronPart, w_neuronPart]; simp only [↓reduceIte]
    · intro j _ hj
      simp [u_neuronPart, v_neuronPart, w_neuronPart, hj]
    · simp
  rw [lagHess, hsum, hinner, sum_nuS_chi, mu0, cchi]
  field_simp
  ring

end Config

end General

end O56

end MAIS05
