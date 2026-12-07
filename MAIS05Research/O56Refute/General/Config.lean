module

public import MAIS05Research.O56Refute.General.Split
public import MAIS05Research.O56Refute.General.Frame

/-!
# Beyond `S₃`, part 4: single-irrep configurations (`def:config`, `thm:config`)

Paper: `paper/o56.tex`, §9 `def:config` ("The configuration θ(𝓕)") and `thm:config`
("Single-irrep configurations"), proof in Appendix F.

Setting: `ρ : G → O(d)` orthogonal (`OrthRep`), `χ = tr ρ`, a balanced rank-one frame
`𝓕 = {p_j r_jᵀ}_{j ∈ ι}` (`ℓ = |ι|`), for each `j` an orthonormal basis `q_{j,1}, …, q_{j,d}`, and an
enumeration `e : Fin m ≃ ι × Fin d` of the `m = ℓd` neurons. `config ρ κ p r q e ∈ Θ_m` is the
parameter with, for neuron `i`, `(j,s) = e i`:
`u(a) = κ p_jᵀρ(a)q_{j,s}`, `v(b) = κ q_{j,s}ᵀρ(b)r_j`, `w(c) = κ p_jᵀρ(c)r_j`.

* `logit_config` (`thm:config`(1), before fixing `κ`): `f_θ(a,b)(c) = (2κ³ℓ/d²) χ(abc⁻¹)`; this
  only uses that `ρ` is orthogonal, the frame, and the orthonormal bases.
* `chiMax`, `Smax = S`, `C0`, `cchi = c_χ`: the constants of §9.
* `thm_config_1`, `thm_config_2_eq`/`_active`/`_slack`, `thm_config_3` (with `qmin_config`),
  `thm_config_4_centered`, `thm_config_5` (with `config_feasible`): items (1)–(5) of `thm:config`.
  The class weights of item (4) are in `General/Weights.lean`.
* `neuron_D1_config`, `sum_marginD1_config`: the first-order identity
  `∇_{ω_i} Σ_{𝒜_S} q_k = 2λ_S (n/d) κ ω_i` for any conjugation-closed `S`.
* `IsUniformKKT`: KKT point of (P) with a uniform multiplier (`def:kkt`).
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

namespace General

variable {G : Type} [Group G] [Fintype G] {d m : ℕ}

/-! ## Generic sums -/

/-- `⟪θ, h⟫ = Σ_i (⟨u_i, u'_i⟩ + ⟨v_i, v'_i⟩ + ⟨w_i, w'_i⟩)`. -/
lemma inner_param_eq (θ h : Param G m) :
    inner ℝ θ h
      = ∑ i, (∑ a, u θ i a * u h i a + ∑ b, v θ i b * v h i b + ∑ c, w θ i c * w h i c) := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_three, u, v, w]
  simp [mul_comm]

/-- `‖θ‖² = Σ_i (‖u_i‖² + ‖v_i‖² + ‖w_i‖²)`. -/
lemma norm_sq_param_eq (θ : Param G m) :
    ‖θ‖ ^ 2 = ∑ i, (∑ a, u θ i a ^ 2 + ∑ b, v θ i b ^ 2 + ∑ c, w θ i c ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, u, v, w]

/-- **Parseval** for an orthonormal basis `{q_s}` of `ℝ^d`: `Σ_s (q_s · z)² = |z|²`. -/
lemma parseval {q : Fin d → Fin d → ℝ}
    (hq : ∀ s s', ∑ k, q s k * q s' k = if s = s' then 1 else 0) (z : Fin d → ℝ) :
    ∑ s, (∑ k, q s k * z k) ^ 2 = ∑ k, z k ^ 2 := by
  have e : ∀ s, (∑ k, q s k * z k) ^ 2 = ∑ k, ∑ l, z k * z l * (q s k * q s l) := by
    intro s
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [e]
  rw [Finset.sum_comm]
  have : ∀ k, ∑ s, ∑ l, z k * z l * (q s k * q s l) = ∑ l, z k * z l * ∑ s, q s k * q s l :=
    fun k ↦ by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
  simp only [this, orthonormal_cols hq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, sq]

lemma bilin_eq_sum (P : Fin d → ℝ) (X : Matrix (Fin d) (Fin d) ℝ) (Q : Fin d → ℝ) :
    bilin P X Q = ∑ l, (∑ k, P k * X k l) * Q l := by
  simp only [bilin, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma bilin_eq_sum' (P : Fin d → ℝ) (X : Matrix (Fin d) (Fin d) ℝ) (Q : Fin d → ℝ) :
    bilin P X Q = ∑ k, P k * ∑ l, X k l * Q l := by
  simp only [bilin, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

lemma bilin_eq_dot (P : Fin d → ℝ) (X : Matrix (Fin d) (Fin d) ℝ) (Q : Fin d → ℝ) :
    bilin P X Q = P ⬝ᵥ (X.mulVec Q) := by
  simp only [bilin, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **The pair identity.** For orthogonal `A, B`, unit `p, r` and an orthonormal basis `{q_s}`:
`Σ_s (pᵀ A q_s + q_sᵀ B r)² = 2 + 2 pᵀ (AB) r`. -/
lemma pair_sum_general (A B : Matrix (Fin d) (Fin d) ℝ) (hA : A * A.transpose = 1)
    (hB : B.transpose * B = 1) (p r : Fin d → ℝ) (hp : ∑ k, p k ^ 2 = 1)
    (hr : ∑ k, r k ^ 2 = 1) {q : Fin d → Fin d → ℝ}
    (hq : ∀ s s', ∑ k, q s k * q s' k = if s = s' then 1 else 0) :
    ∑ s, (bilin p A (q s) + bilin (q s) B r) ^ 2 = 2 + 2 * bilin p (A * B) r := by
  set x : Fin d → ℝ := fun l ↦ ∑ k, p k * A k l with hx
  set y : Fin d → ℝ := fun k ↦ ∑ l, B k l * r l with hy
  have e : ∀ s, bilin p A (q s) + bilin (q s) B r = ∑ k, q s k * (x k + y k) := by
    intro s
    rw [bilin_eq_sum, bilin_eq_sum']
    simp only [hx, hy, mul_add, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [e, parseval hq]
  have hxx : ∑ k, x k ^ 2 = 1 := by
    have : ∀ l, x l ^ 2 = ∑ k, ∑ k', p k * p k' * (A k l * A k' l) := by
      intro l; simp only [hx, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [this]
    rw [Finset.sum_comm]
    have : ∀ k, ∑ l, ∑ k', p k * p k' * (A k l * A k' l)
        = ∑ k', p k * p k' * (A * A.transpose) k k' := by
      intro k; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      simp [Matrix.mul_apply, Finset.mul_sum]
    simp only [this, hA, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    simpa [sq] using hp
  have hyy : ∑ k, y k ^ 2 = 1 := by
    have : ∀ k, y k ^ 2 = ∑ l, ∑ l', r l * r l' * (B k l * B k l') := by
      intro k; simp only [hy, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [this]
    rw [Finset.sum_comm]
    have : ∀ l, ∑ k, ∑ l', r l * r l' * (B k l * B k l')
        = ∑ l', r l * r l' * (B.transpose * B) l l' := by
      intro l; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l' _ ↦ ?_
      simp [Matrix.mul_apply, Finset.mul_sum]
    simp only [this, hB, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    simpa [sq] using hr
  have hxy : ∑ k, x k * y k = bilin p (A * B) r := by
    have e1 : ∑ k, x k * y k = (Matrix.vecMul p A) ⬝ᵥ (A.mulVec 0 + B.mulVec r) := by
      simp [hx, hy, dotProduct, Matrix.vecMul, Matrix.mulVec]
    rw [e1, Matrix.mulVec_zero, zero_add, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      bilin_eq_dot]
  have : ∀ k, (x k + y k) ^ 2 = x k ^ 2 + y k ^ 2 + 2 * (x k * y k) := fun k ↦ by ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hxx, hyy, hxy]
  ring

/-! ## Reindexing and the trilinear form on `V_{[ρ]}` (`eq:Tmatrix` and its gradient) -/

lemma sum_c_reindex {R : Type*} [AddCommMonoid R] (a b : G) (F : G → G → R) :
    ∑ c, F (a * b * c⁻¹) c = ∑ g, F g (g⁻¹ * a * b) :=
  Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft (a * b))) _ _ fun c ↦ by
    simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulLeft]
    congr 1; group

lemma sum_a_reindex {R : Type*} [AddCommMonoid R] (b c : G) (F : G → G → R) :
    ∑ a, F (a * b * c⁻¹) a = ∑ g, F g (g * c * b⁻¹) :=
  Fintype.sum_equiv (Equiv.mulRight (b * c⁻¹)) _ _ fun a ↦ by
    simp only [Equiv.coe_mulRight]
    congr 1 <;> group

section Lambda

variable {ρ : OrthRep G d} {φ : G → ℝ} {lam : ℝ}

lemma frobG_mat (ρ : OrthRep G d) (g h : G) : frobG (mat ρ g) (mat ρ h) = chi ρ (g * h⁻¹) := by
  rw [frobG_eq_trace, ← mat_inv, ← mat_mul, chi, ← chi, chi_mul_comm, ← chi_inv]
  congr 1; group

lemma sum_smul_transpose_mul (hN : ∑ g, φ g • mat ρ g = lam • (1 : Matrix (Fin d) (Fin d) ℝ))
    (Q : Matrix (Fin d) (Fin d) ℝ) :
    ∑ g, φ g • ((mat ρ g).transpose * Q) = lam • Q := by
  have : ∑ g, φ g • ((mat ρ g).transpose * Q) = (∑ g, φ g • mat ρ g).transpose * Q := by
    rw [Matrix.transpose_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun g _ ↦ by rw [Matrix.transpose_smul, Matrix.smul_mul]
  rw [this, hN, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul]

lemma sum_smul_mul (hN : ∑ g, φ g • mat ρ g = lam • (1 : Matrix (Fin d) (Fin d) ℝ))
    (Q : Matrix (Fin d) (Fin d) ℝ) :
    ∑ g, φ g • (mat ρ g * Q) = lam • Q := by
  have : ∑ g, φ g • (mat ρ g * Q) = (∑ g, φ g • mat ρ g) * Q := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun g _ ↦ by rw [Matrix.smul_mul]
  rw [this, hN, Matrix.smul_mul, Matrix.one_mul]

/-- `Σ_c φ(abc⁻¹) u_Z(c) = λ ⟨Z, ρ(a)ρ(b)⟩_F` when `Σ_g φ(g) ρ(g) = λ·1`. -/
lemma sum_c_coef (hN : ∑ g, φ g • mat ρ g = lam • (1 : Matrix (Fin d) (Fin d) ℝ))
    (a b : G) (Z : Matrix (Fin d) (Fin d) ℝ) :
    ∑ c, φ (a * b * c⁻¹) * coef ρ Z c = lam * frobG Z (mat ρ a * mat ρ b) := by
  rw [sum_c_reindex a b (fun g c ↦ φ g * coef ρ Z c)]
  have : ∀ g, φ g * coef ρ Z (g⁻¹ * a * b)
      = frobG Z (φ g • ((mat ρ g).transpose * (mat ρ a * mat ρ b))) := by
    intro g
    rw [frobG_smul, coef, mat_mul, mat_mul, mat_inv, Matrix.mul_assoc]
  rw [Finset.sum_congr rfl fun g _ ↦ this g, ← frobG_sum, sum_smul_transpose_mul hN, frobG_smul]

/-- `Σ_a φ(abc⁻¹) u_X(a) = λ ⟨X, ρ(c)ρ(b)ᵀ⟩_F` when `Σ_g φ(g) ρ(g) = λ·1`. -/
lemma sum_a_coef (hN : ∑ g, φ g • mat ρ g = lam • (1 : Matrix (Fin d) (Fin d) ℝ))
    (b c : G) (X : Matrix (Fin d) (Fin d) ℝ) :
    ∑ a, φ (a * b * c⁻¹) * coef ρ X a = lam * frobG X (mat ρ c * (mat ρ b).transpose) := by
  rw [sum_a_reindex b c (fun g a ↦ φ g * coef ρ X a)]
  have : ∀ g, φ g * coef ρ X (g * c * b⁻¹)
      = frobG X (φ g • (mat ρ g * (mat ρ c * (mat ρ b).transpose))) := by
    intro g
    rw [frobG_smul, coef, mat_mul, mat_mul, mat_inv, Matrix.mul_assoc]
  rw [Finset.sum_congr rfl fun g _ ↦ this g, ← frobG_sum, sum_smul_mul hN, frobG_smul]

/-- Linearity: `Σ_b c_b ⟨Z, A ρ(b)⟩_F = ⟨Z, A (Σ_b c_b ρ(b))⟩_F`. -/
lemma sum_mul_frobG_left (c : G → ℝ) (Z A : Matrix (Fin d) (Fin d) ℝ) :
    ∑ b, c b * frobG Z (A * mat ρ b) = frobG Z (A * ∑ b, c b • mat ρ b) := by
  rw [Matrix.mul_sum, frobG_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [Matrix.mul_smul, frobG_smul]

lemma sum_mul_frobG_right (c : G → ℝ) (Z B : Matrix (Fin d) (Fin d) ℝ) :
    ∑ b, c b * frobG Z (mat ρ b * B) = frobG Z ((∑ b, c b • mat ρ b) * B) := by
  rw [Finset.sum_mul, frobG_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [Matrix.smul_mul, frobG_smul]

variable (hS : SchurOrthogonal ρ)
include hS

/-- Gradient of the trilinear form in `u` at `(u_X, u_Y, u_Z)`:
`Σ_{b,c} φ(abc⁻¹) u_Y(b) u_Z(c) = λ (n/d) u_{ZYᵀ}(a)`. -/
lemma sum_bc_coef (hN : ∑ g, φ g • mat ρ g = lam • (1 : Matrix (Fin d) (Fin d) ℝ))
    (a : G) (Y Z : Matrix (Fin d) (Fin d) ℝ) :
    ∑ b, ∑ c, φ (a * b * c⁻¹) * coef ρ Y b * coef ρ Z c
      = lam * ((Fintype.card G : ℝ) / d) * coef ρ (Z * Y.transpose) a := by
  have e : ∀ b, ∑ c, φ (a * b * c⁻¹) * coef ρ Y b * coef ρ Z c
      = lam * (coef ρ Y b * frobG Z (mat ρ a * mat ρ b)) := by
    intro b
    rw [mul_left_comm, ← sum_c_coef hN a b Z, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  rw [Finset.sum_congr rfl fun b _ ↦ e b, ← Finset.mul_sum, sum_mul_frobG_left,
    hS.sum_coef_smul, Matrix.mul_smul, frobG_smul, frobG_mul_right, coef]
  ring

/-- Gradient of the trilinear form in `v` at `(u_X, u_Y, u_Z)`:
`Σ_{a,c} φ(abc⁻¹) u_X(a) u_Z(c) = λ (n/d) u_{XᵀZ}(b)`. -/
lemma sum_ac_coef (hN : ∑ g, φ g • mat ρ g = lam • (1 : Matrix (Fin d) (Fin d) ℝ))
    (b : G) (X Z : Matrix (Fin d) (Fin d) ℝ) :
    ∑ a, ∑ c, φ (a * b * c⁻¹) * coef ρ X a * coef ρ Z c
      = lam * ((Fintype.card G : ℝ) / d) * coef ρ (X.transpose * Z) b := by
  have e : ∀ a, ∑ c, φ (a * b * c⁻¹) * coef ρ X a * coef ρ Z c
      = lam * (coef ρ X a * frobG Z (mat ρ a * mat ρ b)) := by
    intro a
    rw [mul_left_comm, ← sum_c_coef hN a b Z, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  rw [Finset.sum_congr rfl fun a _ ↦ e a, ← Finset.mul_sum, sum_mul_frobG_right,
    hS.sum_coef_smul, Matrix.smul_mul, frobG_smul, frobG_mul_left, coef]
  ring

/-- Gradient of the trilinear form in `w` at `(u_X, u_Y, u_Z)`:
`Σ_{a,b} φ(abc⁻¹) u_X(a) u_Y(b) = λ (n/d) u_{XY}(c)`. -/
lemma sum_ab_coef (hN : ∑ g, φ g • mat ρ g = lam • (1 : Matrix (Fin d) (Fin d) ℝ))
    (c : G) (X Y : Matrix (Fin d) (Fin d) ℝ) :
    ∑ a, ∑ b, φ (a * b * c⁻¹) * coef ρ X a * coef ρ Y b
      = lam * ((Fintype.card G : ℝ) / d) * coef ρ (X * Y) c := by
  rw [Finset.sum_comm]
  have e : ∀ b, ∑ a, φ (a * b * c⁻¹) * coef ρ X a * coef ρ Y b
      = lam * (coef ρ Y b * frobG (mat ρ c) (X * mat ρ b)) := by
    intro b
    have h1 : frobG (mat ρ c) (X * mat ρ b) = frobG X (mat ρ c * (mat ρ b).transpose) := by
      rw [frobG_comm, frobG_mul_right, Matrix.transpose_transpose, frobG_comm]
    rw [h1, mul_left_comm, ← sum_a_coef hN b c X, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [Finset.sum_congr rfl fun b _ ↦ e b, ← Finset.mul_sum]
  simp only [frobG_comm (mat ρ c)]
  have : ∀ b, coef ρ Y b * frobG (X * mat ρ b) (mat ρ c)
      = frobG (mat ρ c) (X * (coef ρ Y b • mat ρ b)) := fun b ↦ by
    rw [Matrix.mul_smul, frobG_smul, frobG_comm]
  rw [Finset.sum_congr rfl fun b _ ↦ this b, ← frobG_sum, ← Matrix.mul_sum, hS.sum_coef_smul,
    Matrix.mul_smul, frobG_smul, coef, frobG_comm]
  ring

end Lambda

/-! ## The per-neuron first-order term -/

lemma trilin_eq_u (φ U V W : G → ℝ) :
    trilin φ U V W = ∑ a, U a * ∑ b, ∑ c, φ (a * b * c⁻¹) * V b * W c := by
  simp only [trilin, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

lemma trilin_eq_v (φ U V W : G → ℝ) :
    trilin φ U V W = ∑ b, V b * ∑ a, ∑ c, φ (a * b * c⁻¹) * U a * W c := by
  simp only [trilin, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

lemma trilin_eq_w (φ U V W : G → ℝ) :
    trilin φ U V W = ∑ c, W c * ∑ a, ∑ b, φ (a * b * c⁻¹) * U a * V b := by
  simp only [trilin, Finset.mul_sum]
  have : ∀ a, ∑ b, ∑ c, φ (a * b * c⁻¹) * U a * V b * W c
      = ∑ c, ∑ b, W c * (φ (a * b * c⁻¹) * U a * V b) := fun a ↦ by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [this]
  rw [Finset.sum_comm]

/-- The first-order term of one neuron against a zero-sum weight `φ`: only the three cross
terms survive (`lem:templates`(a)). -/
lemma sum_neuron_D1 {φ : G → ℝ} (hφ : ∑ g, φ g = 0) (U V W Uh Vh Wh : G → ℝ) :
    ∑ a, ∑ b, ∑ c, φ (a * b * c⁻¹) *
        (2 * (U a + V b) * (Uh a + Vh b) * W c + (U a + V b) ^ 2 * Wh c)
      = 2 * (trilin φ Uh V W + trilin φ U Vh W + trilin φ U V Wh) := by
  have e : ∀ a b c, φ (a * b * c⁻¹) *
        (2 * (U a + V b) * (Uh a + Vh b) * W c + (U a + V b) ^ 2 * Wh c)
      = φ (a * b * c⁻¹) * (2 * U a * Uh a * W c + U a ^ 2 * Wh c)
        + φ (a * b * c⁻¹) * (2 * V b * Vh b * W c + V b ^ 2 * Wh c)
        + 2 * (φ (a * b * c⁻¹) * Uh a * V b * W c + φ (a * b * c⁻¹) * U a * Vh b * W c
          + φ (a * b * c⁻¹) * U a * V b * Wh c) := fun a b c ↦ by ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_template_ac hφ (fun a c ↦ 2 * U a * Uh a * W c + U a ^ 2 * Wh c),
    sum_template_bc hφ (fun b c ↦ 2 * V b * Vh b * W c + V b ^ 2 * Wh c), zero_add, trilin]

/-! ## The configuration `θ(𝓕)` (`def:config`) -/

section Configuration

variable (ρ : OrthRep G d) {ι : Type*} [Fintype ι]

/-- The three embeddings `(u, v, w)` of the neuron `(j, s)` of `θ(𝓕)`. -/
def configUVW (κ : ℝ) (p r : ι → Fin d → ℝ) (q : ι → Fin d → Fin d → ℝ) (js : ι × Fin d)
    (g : G) : Fin 3 → ℝ :=
  ![κ * bilin (p js.1) (mat ρ g) (q js.1 js.2), κ * bilin (q js.1 js.2) (mat ρ g) (r js.1),
    κ * bilin (p js.1) (mat ρ g) (r js.1)]

/-- **The configuration `θ(𝓕)`** (`def:config`): for neuron `i` with `e i = (j, s)`,
`u(a) = κ p_jᵀρ(a)q_{j,s}`, `v(b) = κ q_{j,s}ᵀρ(b)r_j`, `w(c) = κ p_jᵀρ(c)r_j`. The paper takes
`m = ℓd` and leaves the enumeration of the neurons implicit; here it is the bijection `e`. -/
def config (κ : ℝ) (p r : ι → Fin d → ℝ) (q : ι → Fin d → Fin d → ℝ) (e : Fin m ≃ ι × Fin d) :
    Param G m :=
  WithLp.toLp 2 fun x ↦ configUVW ρ κ p r q (e x.1) x.2.2 x.2.1

variable {ρ} {κ : ℝ} {p r : ι → Fin d → ℝ} {q : ι → Fin d → Fin d → ℝ} {e : Fin m ≃ ι × Fin d}

lemma u_config (i : Fin m) (a : G) :
    u (config ρ κ p r q e) i a = κ * bilin (p (e i).1) (mat ρ a) (q (e i).1 (e i).2) := rfl

lemma v_config (i : Fin m) (b : G) :
    v (config ρ κ p r q e) i b = κ * bilin (q (e i).1 (e i).2) (mat ρ b) (r (e i).1) := rfl

lemma w_config (i : Fin m) (c : G) :
    w (config ρ κ p r q e) i c = κ * bilin (p (e i).1) (mat ρ c) (r (e i).1) := rfl

lemma coef_smul_rankOne (κ : ℝ) (P Q : Fin d → ℝ) (g : G) :
    coef ρ (κ • rankOne P Q) g = κ * bilin P (mat ρ g) Q := by
  rw [coef, frobG_comm, frobG_smul, frobG_comm, frobG_rankOne]

lemma u_config_coef (i : Fin m) :
    u (config ρ κ p r q e) i = coef ρ (κ • rankOne (p (e i).1) (q (e i).1 (e i).2)) := by
  funext a; rw [coef_smul_rankOne]; rfl

lemma v_config_coef (i : Fin m) :
    v (config ρ κ p r q e) i = coef ρ (κ • rankOne (q (e i).1 (e i).2) (r (e i).1)) := by
  funext b; rw [coef_smul_rankOne]; rfl

lemma w_config_coef (i : Fin m) :
    w (config ρ κ p r q e) i = coef ρ (κ • rankOne (p (e i).1) (r (e i).1)) := by
  funext c; rw [coef_smul_rankOne]; rfl

/-- Sums over the `m` neurons are sums over the pairs `(j, s)`. -/
lemma sum_neurons_config (F : ι × Fin d → ℝ) : ∑ i : Fin m, F (e i) = ∑ j, ∑ s, F (j, s) := by
  rw [Equiv.sum_comp e F, Fintype.sum_prod_type]

/-! ### (1) the logits -/

/-- **`thm:config`(1)**, general form: `f_θ(a,b)(c) = (2κ³ℓ/d²) χ(abc⁻¹)`. Uses only that `ρ` is
orthogonal, that `𝓕` is a balanced rank-one frame and that each `{q_{j,s}}_s` is orthonormal. -/
theorem logit_config (hF : BalancedRankOneFrame p r)
    (hq : ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0) (a b c : G) :
    logit .quad (config ρ κ p r q e) a b c
      = 2 * κ ^ 3 * (Fintype.card ι : ℝ) / (d : ℝ) ^ 2 * chi ρ (a * b * c⁻¹) := by
  simp only [logit, Activation.fn_quad, u_config, v_config, w_config]
  rw [sum_neurons_config (fun js ↦ (κ * bilin (p js.1) (mat ρ a) (q js.1 js.2)
    + κ * bilin (q js.1 js.2) (mat ρ b) (r js.1)) ^ 2 * (κ * bilin (p js.1) (mat ρ c) (r js.1)))]
  have hpair : ∀ j, ∑ s, (κ * bilin (p j) (mat ρ a) (q j s)
      + κ * bilin (q j s) (mat ρ b) (r j)) ^ 2 * (κ * bilin (p j) (mat ρ c) (r j))
      = 2 * κ ^ 3 * bilin (p j) (mat ρ c) (r j)
        + 2 * κ ^ 3 * (bilin (p j) (mat ρ (a * b)) (r j) * bilin (p j) (mat ρ c) (r j)) := by
    intro j
    have h := pair_sum_general (mat ρ a) (mat ρ b) (mat_mul_transpose ρ a) (mat_transpose_mul ρ b)
      (p j) (r j) (hF.unit_p j) (hF.unit_r j) (hq j)
    rw [← mat_mul] at h
    calc _ = κ ^ 3 * bilin (p j) (mat ρ c) (r j) * ∑ s,
          (bilin (p j) (mat ρ a) (q j s) + bilin (q j s) (mat ρ b) (r j)) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ ↦ by ring
      _ = _ := by rw [h]; ring
  simp only [hpair, Finset.sum_add_distrib, ← Finset.mul_sum, hF.sum_bilin,
    hF.sum_bilin_mul, frobG_mat]
  ring

/-! ### (3) the norm -/

/-- `‖θ(𝓕)‖² = 3nℓκ²` (`thm:config`(3), first part). -/
theorem norm_sq_config (hS : SchurOrthogonal ρ) (hd : 0 < d) (hF : BalancedRankOneFrame p r)
    (hq : ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0) :
    ‖config ρ κ p r q e‖ ^ 2 = 3 * Fintype.card G * Fintype.card ι * κ ^ 2 := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have hsq : ∀ (P Q : Fin d → ℝ), ∑ k, P k ^ 2 = 1 → ∑ k, Q k ^ 2 = 1 →
      ∑ g, coef ρ (κ • rankOne P Q) g ^ 2 = ((Fintype.card G : ℝ) / d) * κ ^ 2 := by
    intro P Q hP hQ
    have := hS.sum_coef_mul (κ • rankOne P Q) (κ • rankOne P Q)
    simp only [sq] at this ⊢
    rw [this, frobG_smul, frobG_comm, frobG_smul, BalancedRankOneFrame.frobG_rankOne_self P Q
      (by simpa [sq] using hP) (by simpa [sq] using hQ)]
    ring
  have hqu : ∀ j s, ∑ k, q j s k ^ 2 = 1 := fun j s ↦ by simpa [sq] using hq j s s
  rw [norm_sq_param_eq]
  simp only [u_config_coef, v_config_coef, w_config_coef]
  rw [sum_neurons_config (fun js ↦ ∑ a, coef ρ (κ • rankOne (p js.1) (q js.1 js.2)) a ^ 2
    + ∑ b, coef ρ (κ • rankOne (q js.1 js.2) (r js.1)) b ^ 2
    + ∑ c, coef ρ (κ • rankOne (p js.1) (r js.1)) c ^ 2)]
  simp only [hsq _ _ (hF.unit_p _) (hqu _ _), hsq _ _ (hqu _ _) (hF.unit_r _),
    hsq _ _ (hF.unit_p _) (hF.unit_r _), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp
  ring

/-! ### (5) the first-order condition -/

lemma rankOne_mul_rankOne_transpose (P R Q : Fin d → ℝ) (hR : ∑ k, R k ^ 2 = 1) :
    rankOne P R * (rankOne Q R).transpose = rankOne P Q := by
  ext k l
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rankOne_apply]
  have : ∑ x, P k * R x * (Q l * R x) = P k * Q l * ∑ x, R x ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [this, hR, mul_one]

lemma rankOne_transpose_mul_rankOne (P Q R : Fin d → ℝ) (hP : ∑ k, P k ^ 2 = 1) :
    (rankOne P Q).transpose * rankOne P R = rankOne Q R := by
  ext k l
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rankOne_apply]
  have : ∑ x, P x * Q k * (P x * R l) = Q k * R l * ∑ x, P x ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [this, hP, mul_one]

lemma rankOne_mul_rankOne (P Q R : Fin d → ℝ) (hQ : ∑ k, Q k ^ 2 = 1) :
    rankOne P Q * rankOne Q R = rankOne P R := by
  ext k l
  simp only [Matrix.mul_apply, rankOne_apply]
  have : ∑ x, P k * Q x * (Q x * R l) = P k * R l * ∑ x, Q x ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [this, hQ, mul_one]

/-- **Per-neuron first-order identity.** For a conjugation-closed `S` and any directions
`(u', v', w')` of neuron `i`:
`Σ_{a,b,c} ν_S(abc⁻¹)[2(u+v)(u'+v')w + (u+v)²w'] = 2 λ_S (n/d) κ (⟨u,u'⟩ + ⟨v,v'⟩ + ⟨w,w'⟩)`,
`λ_S = Σ_g ν_S(g)χ(g)/d`; i.e. `∇_{ω_i} Σ_{𝒜_S} q_k = 2λ_S(n/d)κ ω_i`. -/
theorem neuron_D1_config [DecidableEq G] (hS : SchurOrthogonal ρ)
    (hF : BalancedRankOneFrame p r)
    (hq : ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0)
    (S : Finset G) (hSc : ∀ g ∈ S, ∀ h : G, h * g * h⁻¹ ∈ S) (i : Fin m)
    (uh vh wh : G → ℝ) :
    ∑ a, ∑ b, ∑ c, nuS S (a * b * c⁻¹) *
        (2 * (u (config ρ κ p r q e) i a + v (config ρ κ p r q e) i b) * (uh a + vh b)
            * w (config ρ κ p r q e) i c
          + (u (config ρ κ p r q e) i a + v (config ρ κ p r q e) i b) ^ 2 * wh c)
      = 2 * ((∑ g, nuS S g * chi ρ g) / d * ((Fintype.card G : ℝ) / d) * κ)
          * (∑ a, u (config ρ κ p r q e) i a * uh a + ∑ b, v (config ρ κ p r q e) i b * vh b
            + ∑ c, w (config ρ κ p r q e) i c * wh c) := by
  set θ := config ρ κ p r q e with hθ
  set lam : ℝ := (∑ g, nuS S g * chi ρ g) / d with hlam
  have hN : ∑ g, nuS S g • mat ρ g = lam • (1 : Matrix (Fin d) (Fin d) ℝ) :=
    hS.sum_classFun_smul (nuS S) (nuS_conj hSc)
  have hqu : ∀ j s, ∑ k, q j s k ^ 2 = 1 := fun j s ↦ by simpa [sq] using hq j s s
  rw [sum_neuron_D1 (sum_nuS S)]
  set X := κ • rankOne (p (e i).1) (q (e i).1 (e i).2) with hX
  set Y := κ • rankOne (q (e i).1 (e i).2) (r (e i).1) with hY
  set Z := κ • rankOne (p (e i).1) (r (e i).1) with hZ
  have hu : u θ i = coef ρ X := u_config_coef i
  have hv : v θ i = coef ρ Y := v_config_coef i
  have hw : w θ i = coef ρ Z := w_config_coef i
  have hZY : Z * Y.transpose = κ • X := by
    rw [hX, hY, hZ, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      rankOne_mul_rankOne_transpose _ _ _ (hF.unit_r _), smul_smul]
  have hXZ : X.transpose * Z = κ • Y := by
    rw [hX, hY, hZ, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      rankOne_transpose_mul_rankOne _ _ _ (hF.unit_p _), smul_smul]
  have hXY : X * Y = κ • Z := by
    rw [hX, hY, hZ, Matrix.smul_mul, Matrix.mul_smul,
      rankOne_mul_rankOne _ _ _ (hqu _ _), smul_smul]
  have coef_smul' : ∀ (c : ℝ) (W : Matrix (Fin d) (Fin d) ℝ) g, coef ρ (c • W) g = c * coef ρ W g :=
    fun c W g ↦ by rw [coef, frobG_comm, frobG_smul, frobG_comm, coef]
  have t1 : trilin (nuS S) uh (v θ i) (w θ i)
      = lam * ((Fintype.card G : ℝ) / d) * κ * ∑ a, u θ i a * uh a := by
    rw [trilin_eq_u, hv, hw]
    simp only [sum_bc_coef hS hN, hZY, coef_smul', hu, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have t2 : trilin (nuS S) (u θ i) vh (w θ i)
      = lam * ((Fintype.card G : ℝ) / d) * κ * ∑ b, v θ i b * vh b := by
    rw [trilin_eq_v, hu, hw]
    simp only [sum_ac_coef hS hN, hXZ, coef_smul', hv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have t3 : trilin (nuS S) (u θ i) (v θ i) wh
      = lam * ((Fintype.card G : ℝ) / d) * κ * ∑ c, w θ i c * wh c := by
    rw [trilin_eq_w, hu, hv]
    simp only [sum_ab_coef hS hN, hXY, coef_smul', hw, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [t1, t2, t3]
  ring

/-- **The first-order identity behind `thm:config`(5)**, for any conjugation-closed `S`:
`Σ_{k ∈ 𝒜_S} Dq_k(θ(𝓕))[h] = 2 λ_S (n/d) κ ⟪θ(𝓕), h⟫` with `λ_S = Σ_g ν_S(g) χ(g) / d`. -/
theorem sum_marginD1_config [DecidableEq G] (hS : SchurOrthogonal ρ)
    (hF : BalancedRankOneFrame p r)
    (hq : ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0)
    (S : Finset G) (hSc : ∀ g ∈ S, ∀ h : G, h * g * h⁻¹ ∈ S) (h : Param G m) :
    ∑ x ∈ activeSet S, marginD1 (config ρ κ p r q e) h x.1 x.2
      = 2 * ((∑ g, nuS S g * chi ρ g) / d * ((Fintype.card G : ℝ) / d) * κ)
          * inner ℝ (config ρ κ p r q e) h := by
  set θ := config ρ κ p r q e with hθ
  rw [sum_activeSet_marginD1]
  have e1 : ∑ a, ∑ b, ∑ c, nuS S (a * b * c⁻¹) * logitD1 θ h a b c
      = ∑ i, ∑ a, ∑ b, ∑ c, nuS S (a * b * c⁻¹) *
        (2 * (u θ i a + v θ i b) * (u h i a + v h i b) * w θ i c
          + (u θ i a + v θ i b) ^ 2 * w h i c) := by
    simp only [logitD1, Finset.mul_sum]
    exact sum_comm4 _
  rw [e1, inner_param_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ neuron_D1_config hS hF hq S hSc i _ _ _

end Configuration

lemma mul_inv_ne_one_of_mem_marginSet' {x : (G × G) × G} (hx : x ∈ marginSet G) :
    x.1.1 * x.1.2 * x.2⁻¹ ≠ 1 := by
  have h1 := mem_marginSet.1 hx
  simp only [rivals, Finset.mem_erase] at h1
  rw [Ne, mul_inv_eq_one]
  exact fun h ↦ h1.1 h.symm

/-! ## The constants `χ_max`, `S`, `C₀`, `c_χ`, `μ₀` -/

section Constants

variable [DecidableEq G] [Nontrivial G] (ρ : OrthRep G d)

lemma univ_erase_one_nonempty : (Finset.univ.erase (1 : G)).Nonempty := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact ⟨g, Finset.mem_erase.2 ⟨hg, Finset.mem_univ g⟩⟩

/-- `χ_max = max_{g ≠ e} χ(g)`. -/
def chiMax : ℝ := (Finset.univ.erase (1 : G)).sup' univ_erase_one_nonempty (chi ρ)

/-- `S = {g ≠ e : χ(g) = χ_max}`. -/
def Smax : Finset G := (Finset.univ.erase (1 : G)).filter fun g ↦ chi ρ g = chiMax ρ

/-- The non-identity elements outside `S`. -/
def Tslack : Finset G := (Finset.univ.erase (1 : G)).filter fun g ↦ chi ρ g ≠ chiMax ρ

/-- The slack `C₀ = min_{g ∉ S ∪ {e}} (d − χ(g))/(d − χ_max) − 1`. The paper sets `C₀ = +∞` when
`S = G ∖ {e}`; then there are no inactive competitors and we put `C₀ = 1` (any positive value
works in `thm_config_2`). -/
def C0 : ℝ :=
  if h : (Tslack ρ).Nonempty then
    (Tslack ρ).inf' h (fun g ↦ ((d : ℝ) - chi ρ g) / ((d : ℝ) - chiMax ρ)) - 1
  else 1

/-- `c_χ = |S| (d − χ_max) / n`. -/
def cchi : ℝ := ((Smax ρ).card : ℝ) * ((d : ℝ) - chiMax ρ) / Fintype.card G

/-- The uniform multiplier `μ₀ = 1 / (c_χ (n/d)² κ)`. -/
def mu0 (κ : ℝ) : ℝ := 1 / (cchi ρ * ((Fintype.card G : ℝ) / d) ^ 2 * κ)

lemma chi_le_chiMax {g : G} (hg : g ≠ 1) : chi ρ g ≤ chiMax ρ :=
  Finset.le_sup' (chi ρ) (Finset.mem_erase.2 ⟨hg, Finset.mem_univ g⟩)

lemma Smax_nonempty : (Smax ρ).Nonempty := by
  obtain ⟨g, hg, h⟩ := Finset.exists_mem_eq_sup' (univ_erase_one_nonempty (G := G)) (chi ρ)
  exact ⟨g, Finset.mem_filter.2 ⟨hg, h.symm⟩⟩

lemma one_not_mem_Smax : (1 : G) ∉ Smax ρ := by
  simp [Smax]

lemma mem_Smax {g : G} : g ∈ Smax ρ ↔ g ≠ 1 ∧ chi ρ g = chiMax ρ := by
  simp [Smax]

lemma Smax_conj : ∀ g ∈ Smax ρ, ∀ h : G, h * g * h⁻¹ ∈ Smax ρ := by
  intro g hg h
  rw [mem_Smax] at hg ⊢
  refine ⟨fun h1 ↦ hg.1 ?_, by rw [chi_conj]; exact hg.2⟩
  have : g = h⁻¹ * (h * g * h⁻¹) * h := by group
  rw [this, h1]; group

/-- For faithful `ρ`, `χ_max < d`. -/
lemma chiMax_lt (hinj : Function.Injective ρ) : chiMax ρ < d := by
  obtain ⟨g, hg, h⟩ := Finset.exists_mem_eq_sup' (univ_erase_one_nonempty (G := G)) (chi ρ)
  rw [chiMax, h]
  exact chi_lt_of_injective ρ hinj (Finset.mem_erase.1 hg).1

/-- `Σ_g ν_S(g) χ(g) = |S| (d − χ_max)`, i.e. `λ_S = n c_χ / d`. -/
lemma sum_nuS_chi : ∑ g, nuS (Smax ρ) g * chi ρ g = ((Smax ρ).card : ℝ) * ((d : ℝ) - chiMax ρ) := by
  simp only [nuS, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, chi_one, Finset.sum_ite_mem, Finset.univ_inter]
  rw [Finset.sum_congr rfl fun g hg ↦ ((mem_Smax ρ).1 hg).2]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

lemma C0_pos (hinj : Function.Injective ρ) : 0 < C0 ρ := by
  unfold C0
  split_ifs with h
  · have hlt := chiMax_lt ρ hinj
    obtain ⟨g, hg, hmin⟩ := Finset.exists_mem_eq_inf' h
      (fun g ↦ ((d : ℝ) - chi ρ g) / ((d : ℝ) - chiMax ρ))
    rw [hmin]
    have hg' := Finset.mem_filter.1 hg
    have hle := chi_le_chiMax ρ (Finset.mem_erase.1 hg'.1).1
    have hlt' : chi ρ g < chiMax ρ := lt_of_le_of_ne hle hg'.2
    rw [sub_pos, one_lt_div (by linarith)]
    linarith
  · exact one_pos

lemma one_add_C0_le {g : G} (hg : g ≠ 1) (hS : g ∉ Smax ρ) :
    1 + C0 ρ ≤ ((d : ℝ) - chi ρ g) / ((d : ℝ) - chiMax ρ) := by
  have hT : g ∈ Tslack ρ := Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hg, Finset.mem_univ g⟩,
    fun h ↦ hS ((mem_Smax ρ).2 ⟨hg, h⟩)⟩
  unfold C0
  split_ifs with h'
  swap; · exact absurd ⟨g, hT⟩ h'
  have := Finset.inf'_le (fun g ↦ ((d : ℝ) - chi ρ g) / ((d : ℝ) - chiMax ρ)) hT
  linarith

end Constants

/-! ## KKT points with a uniform multiplier (`def:kkt`) -/

/-- **KKT point of (P) with a uniform multiplier** (`def:kkt` with the uniform multipliers of
§3.4): `θ` is feasible (`q_k(θ) ≥ 1` on `𝒦`), the nonempty set `A ⊆ 𝒦` consists of active
constraints (`q_k(θ) = 1`), `μ₀ > 0`, and `2θ = μ₀ Σ_{k ∈ A} ∇q_k(θ)`, tested against every
direction `h` (`marginD1 θ h k = Dq_k(θ)[h]`, the linear term of the exact expansion
`margin_add`). This is the form used in `TrapFamily.kkt`. -/
structure IsUniformKKT [Nontrivial G] (θ : Param G m) (A : Finset ((G × G) × G)) (μ₀ : ℝ) :
    Prop where
  nonempty : A.Nonempty
  subset : A ⊆ marginSet G
  pos : 0 < μ₀
  feasible : ∀ x ∈ marginSet G, 1 ≤ margin θ x.1 x.2
  active : ∀ x ∈ A, margin θ x.1 x.2 = 1
  stationary : ∀ h : Param G m, μ₀ * ∑ x ∈ A, marginD1 θ h x.1 x.2 = 2 * inner ℝ θ h

/-! ## `thm:config` -/

section Theorem

variable [DecidableEq G] [Nontrivial G] {ρ : OrthRep G d} {ι : Type*} [Fintype ι] [Nonempty ι]
  {κ : ℝ} {p r : ι → Fin d → ℝ} {q : ι → Fin d → Fin d → ℝ} {e : Fin m ≃ ι × Fin d}

lemma kappa_pos (hinj : Function.Injective ρ) (hd : 0 < d)
    (hκ : κ ^ 3 = (d : ℝ) ^ 2 / (2 * Fintype.card ι * ((d : ℝ) - chiMax ρ))) : 0 < κ := by
  have hlt := chiMax_lt ρ hinj
  have hℓ : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hpos : 0 < (d : ℝ) ^ 2 / (2 * Fintype.card ι * ((d : ℝ) - chiMax ρ)) := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    apply div_pos (by positivity)
    have : 0 < (d : ℝ) - chiMax ρ := by linarith
    positivity
  by_contra h
  replace h := not_lt.1 h
  have : κ ^ 3 ≤ 0 := by
    have : κ ^ 3 = κ * κ ^ 2 := by ring
    rw [this]; exact mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg κ)
  linarith

/-- **`thm:config`(1)** ("Single-irrep configurations"): for a faithful orthogonal `ρ`, a balanced
rank-one frame and `κ³ = d²/(2ℓ(d − χ_max))`,
`f_θ(a,b)(c) = χ(abc⁻¹)/(d − χ_max)`. -/
theorem thm_config_1 (hinj : Function.Injective ρ) (hd : 0 < d) (hF : BalancedRankOneFrame p r)
    (hq : ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0)
    (hκ : κ ^ 3 = (d : ℝ) ^ 2 / (2 * Fintype.card ι * ((d : ℝ) - chiMax ρ))) (a b c : G) :
    logit .quad (config ρ κ p r q e) a b c = chi ρ (a * b * c⁻¹) / ((d : ℝ) - chiMax ρ) := by
  have hlt := chiMax_lt ρ hinj
  have hℓ : (Fintype.card ι : ℝ) ≠ 0 := by have := Fintype.card_pos (α := ι); positivity
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have hdc : (d : ℝ) - chiMax ρ ≠ 0 := by linarith
  rw [logit_config hF hq, hκ]
  field_simp

/-- **`thm:config`(2)**: `q_{abc}(θ) = (d − χ(abc⁻¹))/(d − χ_max)`. -/
theorem thm_config_2_eq (hinj : Function.Injective ρ) (hd : 0 < d)
    (hF : BalancedRankOneFrame p r)
    (hq : ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0)
    (hκ : κ ^ 3 = (d : ℝ) ^ 2 / (2 * Fintype.card ι * ((d : ℝ) - chiMax ρ)))
    (x : (G × G) × G) :
    margin (config ρ κ p r q e) x.1 x.2
      = ((d : ℝ) - chi ρ (x.1.1 * x.1.2 * x.2⁻¹)) / ((d : ℝ) - chiMax ρ) := by
  simp only [margin, logitVec, thm_config_1 hinj hd hF hq hκ, mul_inv_cancel, chi_one]
  ring

/-- **`thm:config`(2)**: the margin is `1` on `𝒜 = 𝒜_S`. -/
theorem thm_config_2_active (hinj : Function.Injective ρ) (hd : 0 < d)
    (hF : BalancedRankOneFrame p r)
    (hq : ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0)
    (hκ : κ ^ 3 = (d : ℝ) ^ 2 / (2 * Fintype.card ι * ((d : ℝ) - chiMax ρ)))
    {x : (G × G) × G} (hx : x ∈ activeSet (Smax ρ)) :
    margin (config ρ κ p r q e) x.1 x.2 = 1 := by
  rw [thm_config_2_eq hinj hd hF hq hκ, ((mem_Smax ρ).1 (mem_activeSet.1 hx)).2]
  have := chiMax_lt ρ hinj
  exact div_self (by linarith)

/-- **`thm:config`(2)**: the margin is at least `1 + C₀` on `𝒦 ∖ 𝒜`, and `C₀ > 0`. -/
theorem thm_config_2_slack (hinj : Function.Injective ρ) (hd : 0 < d)
    (hF : BalancedRankOneFrame p r)
    (hq : ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0)
    (hκ : κ ^ 3 = (d : ℝ) ^ 2 / (2 * Fintype.card ι * ((d : ℝ) - chiMax ρ)))
    {x : (G × G) × G} (hx : x ∈ marginSet G) (hA : x ∉ activeSet (Smax ρ)) :
    0 < C0 ρ ∧ 1 + C0 ρ ≤ margin (config ρ κ p r q e) x.1 x.2 := by
  refine ⟨C0_pos ρ hinj, ?_⟩
  rw [thm_config_2_eq hinj hd hF hq hκ]
  exact one_add_C0_le ρ (mul_inv_ne_one_of_mem_marginSet' hx) (fun h ↦ hA (mem_activeSet.2 h))

/-- Feasibility: every margin of `θ(𝓕)` on `𝒦` is at least `1`. -/
theorem config_feasible (hinj : Function.Injective ρ) (hd : 0 < d)
    (hF : BalancedRankOneFrame p r)
    (hq : ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0)
    (hκ : κ ^ 3 = (d : ℝ) ^ 2 / (2 * Fintype.card ι * ((d : ℝ) - chiMax ρ)))
    {x : (G × G) × G} (hx : x ∈ marginSet G) : 1 ≤ margin (config ρ κ p r q e) x.1 x.2 := by
  by_cases hA : x ∈ activeSet (Smax ρ)
  · rw [thm_config_2_active hinj hd hF hq hκ hA]
  · have := thm_config_2_slack (e := e) hinj hd hF hq hκ hx hA
    linarith

/-- `q_min(θ(𝓕)) = 1`. -/
theorem qmin_config (hinj : Function.Injective ρ) (hd : 0 < d)
    (hF : BalancedRankOneFrame p r)
    (hq : ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0)
    (hκ : κ ^ 3 = (d : ℝ) ^ 2 / (2 * Fintype.card ι * ((d : ℝ) - chiMax ρ))) :
    qmin (config ρ κ p r q e) = 1 := by
  apply le_antisymm
  · obtain ⟨g, hg⟩ := Smax_nonempty ρ
    have hx : ((g, (1 : G)), (1 : G)) ∈ activeSet (Smax ρ) := by
      rw [mem_activeSet]; simpa using hg
    have hmem := activeSet_subset (one_not_mem_Smax ρ) hx
    rw [← thm_config_2_active (e := e) hinj hd hF hq hκ hx]
    exact qmin_le _ (mem_marginSet.1 hmem)
  · exact le_qmin fun p' c hc ↦ config_feasible hinj hd hF hq hκ (x := (p', c))
      (mem_marginSet.2 hc)

/-- **`thm:config`(3)**: `‖θ‖² = 3nℓκ²` and `γ̄(θ) = (3nℓκ²)^{−3/2}`. -/
theorem thm_config_3 (hS : SchurOrthogonal ρ) (hinj : Function.Injective ρ) (hd : 0 < d)
    (hF : BalancedRankOneFrame p r)
    (hq : ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0)
    (hκ : κ ^ 3 = (d : ℝ) ^ 2 / (2 * Fintype.card ι * ((d : ℝ) - chiMax ρ))) :
    ‖config ρ κ p r q e‖ ^ 2 = 3 * Fintype.card G * Fintype.card ι * κ ^ 2 ∧
      gammaBar (config ρ κ p r q e)
        = (3 * Fintype.card G * Fintype.card ι * κ ^ 2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hn := norm_sq_config (e := e) (κ := κ) hS hd hF hq
  refine ⟨hn, ?_⟩
  rw [gammaBar, qmin_config hinj hd hF hq hκ]
  have hpos : (0 : ℝ) ≤ 3 * Fintype.card G * Fintype.card ι * κ ^ 2 := by positivity
  have hnorm : ‖config ρ κ p r q e‖ = (3 * Fintype.card G * Fintype.card ι * κ ^ 2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← hn, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  rw [hnorm, ← Real.rpow_natCast, ← Real.rpow_mul hpos, Real.rpow_neg hpos]
  norm_num

/-- **`thm:config`(4)**, first part: the centred logits equal the logits, `ℓ̃_θ = f_θ`. -/
theorem thm_config_4_centered (hS : SchurOrthogonal ρ) (hinj : Function.Injective ρ)
    (hd : 2 ≤ d) (hF : BalancedRankOneFrame p r)
    (hq : ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0)
    (hκ : κ ^ 3 = (d : ℝ) ^ 2 / (2 * Fintype.card ι * ((d : ℝ) - chiMax ρ)))
    (x : G × G × G) :
    centeredLogit .quad (config ρ κ p r q e) x
      = chi ρ (x.1 * x.2.1 * x.2.2⁻¹) / ((d : ℝ) - chiMax ρ) := by
  have hd0 : 0 < d := by omega
  simp only [centeredLogit, thm_config_1 hinj hd0 hF hq hκ, ← Finset.sum_div,
    sum_mul_inv_c x.1 x.2.1 (chi ρ), hS.sum_chi_eq_zero hd]
  simp

/-- **`thm:config`(5)**: `θ(𝓕)` is a KKT point of (P) with the uniform multiplier
`μ₀ = 1/(c_χ (n/d)² κ)`, `c_χ = |S|(d − χ_max)/n`, on `𝒜 = 𝒜_S`:
`μ₀ Σ_{k ∈ 𝒜} ∇q_k(θ) = 2θ`, `θ` feasible, all `k ∈ 𝒜` active. -/
theorem thm_config_5 (hS : SchurOrthogonal ρ) (hinj : Function.Injective ρ) (hd : 0 < d)
    (hF : BalancedRankOneFrame p r)
    (hq : ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0)
    (hκ : κ ^ 3 = (d : ℝ) ^ 2 / (2 * Fintype.card ι * ((d : ℝ) - chiMax ρ))) :
    IsUniformKKT (config ρ κ p r q e) (activeSet (Smax ρ)) (mu0 ρ κ) := by
  have hκ0 := kappa_pos hinj hd hκ
  have hlt := chiMax_lt ρ hinj
  have hSc : (0 : ℝ) < (Smax ρ).card := by exact_mod_cast (Smax_nonempty ρ).card_pos
  have hn : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdc : (0 : ℝ) < (d : ℝ) - chiMax ρ := by linarith
  refine ⟨?_, activeSet_subset (one_not_mem_Smax ρ), ?_, fun x hx ↦
    config_feasible hinj hd hF hq hκ hx, fun x hx ↦ thm_config_2_active hinj hd hF hq hκ hx,
    fun h ↦ ?_⟩
  · obtain ⟨g, hg⟩ := Smax_nonempty ρ
    exact ⟨((g, 1), 1), by rw [mem_activeSet]; simpa using hg⟩
  · unfold mu0 cchi; positivity
  · rw [sum_marginD1_config hS hF hq (Smax ρ) (Smax_conj ρ) h, sum_nuS_chi, mu0, cchi]
    field_simp

end Theorem

end General

end O56

end MAIS05
