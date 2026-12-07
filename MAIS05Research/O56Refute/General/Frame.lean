module

public import MAIS05Research.O56Refute.Family
public import MAIS05Research.O56Refute.General.Rep

/-!
# Beyond `S₃`, part 3: balanced rank-one frames (`def:brf`, `lem:brf`)

Paper: `paper/o56.tex`, §9 `def:brf` ("Balanced rank-one frame") and Appendix F `lem:brf`
("Frames exist").

* `rankOne p r = p rᵀ`, `bilin P X Q = Pᵀ X Q = ⟨P Qᵀ, X⟩_F`.
* `BalancedRankOneFrame p r` (`def:brf`): a family `M_j = p_j r_jᵀ` (`j ∈ ι`, `ℓ = |ι|`) with unit
  `p_j, r_j`, `Σ_j M_j = 0` and `Σ_j ⟨M_j, X⟩_F M_j = (ℓ/d²) X` for all `X`.
* `BalancedRankOneFrame.card_ge` (`lem:brf`(a)): `ℓ ≥ d² + 1` (for `d ≥ 1`).
* `productFrame` (`lem:brf`(b)): `{p^{(b)}_a r_bᵀ}` is a balanced rank-one frame of size `d(d+1)`
  whenever each `{p^{(b)}_a}_a` is a regular simplex of `d+1` unit vectors (pairwise inner
  products `−1/d`) and `{r_b}` is an orthonormal basis. The simplex facts `Σ_a p_a = 0`
  (`simplex_sum_eq_zero`) and `Σ_a p_a p_aᵀ = ((d+1)/d) I` (`simplex_tight`) are proved.
* `pentagonFrame` (`lem:brf`(c)): for `d = 2`, `M_j = e(α + jπ/5) e(β + 3jπ/5)ᵀ` is a balanced
  rank-one frame of size `5`, and `pentagon_inner` its Gram entries `⟨M_j, M_k⟩_F = −1/4` (`j ≠ k`):
  a regular simplex in `M₂(ℝ) ≅ ℝ⁴`.
* `BalancedRankOneFrame.orthogonal` (`lem:brf`(d)): `{R₁ M_j R₂ᵀ}` is again a balanced rank-one
  frame for `R₁, R₂ ∈ O(d)`.
* `BalancedRankOneFrame.inner_eq_of_card` (supplement): every balanced rank-one frame of the
  minimal size `d² + 1` is a regular simplex (`⟨M_j, M_k⟩_F = −1/d²` for `j ≠ k`).
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

namespace General

variable {d : ℕ}

/-- The rank-one matrix `p rᵀ`. -/
def rankOne (p r : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ := Matrix.vecMulVec p r

/-- The bilinear form `Pᵀ X Q = Σ_{kl} P_k X_{kl} Q_l`. -/
def bilin (P : Fin d → ℝ) (X : Matrix (Fin d) (Fin d) ℝ) (Q : Fin d → ℝ) : ℝ :=
  ∑ k, ∑ l, P k * X k l * Q l

lemma rankOne_apply (p r : Fin d → ℝ) (k l : Fin d) : rankOne p r k l = p k * r l := rfl

lemma frobG_rankOne (p r : Fin d → ℝ) (X : Matrix (Fin d) (Fin d) ℝ) :
    frobG (rankOne p r) X = bilin p X r := by
  simp only [frobG, rankOne_apply, bilin]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Balanced rank-one frame** (`def:brf`): `M_j = p_j r_jᵀ`, `j ∈ ι`, with unit vectors
`p_j, r_j`, `Σ_j M_j = 0` and `Σ_j ⟨M_j, X⟩_F M_j = (ℓ/d²) X` for all `X`, where `ℓ = |ι|`. -/
structure BalancedRankOneFrame {ι : Type*} [Fintype ι] (p r : ι → Fin d → ℝ) : Prop where
  unit_p : ∀ j, ∑ k, p j k ^ 2 = 1
  unit_r : ∀ j, ∑ k, r j k ^ 2 = 1
  balanced : ∑ j, rankOne (p j) (r j) = 0
  tight : ∀ X : Matrix (Fin d) (Fin d) ℝ,
    ∑ j, frobG (rankOne (p j) (r j)) X • rankOne (p j) (r j) = ((Fintype.card ι : ℝ) / d ^ 2) • X

namespace BalancedRankOneFrame

variable {ι : Type*} [Fintype ι] {p r : ι → Fin d → ℝ}

/-- The balance condition, tested against `X`. -/
lemma sum_bilin (hF : BalancedRankOneFrame p r) (X : Matrix (Fin d) (Fin d) ℝ) :
    ∑ j, bilin (p j) X (r j) = 0 := by
  have := congrArg (frobG X) hF.balanced
  rw [frobG_sum] at this
  simp only [frobG_comm X, frobG_rankOne] at this
  simpa [frobG] using this

/-- The tightness condition, tested against `Y`. -/
lemma sum_bilin_mul (hF : BalancedRankOneFrame p r) (X Y : Matrix (Fin d) (Fin d) ℝ) :
    ∑ j, bilin (p j) X (r j) * bilin (p j) Y (r j)
      = ((Fintype.card ι : ℝ) / d ^ 2) * frobG X Y := by
  have := congrArg (frobG Y) (hF.tight X)
  rw [frobG_sum, frobG_smul, frobG_comm Y X] at this
  rw [← this]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [frobG_smul, frobG_rankOne, frobG_comm, frobG_rankOne]

/-- **`lem:brf`(a)**: every nonempty balanced rank-one frame in `M_d(ℝ)`, `d ≥ 1`, has
`ℓ ≥ d² + 1`. (The empty family satisfies the three conditions of `def:brf` vacuously, with
`ℓ = 0`; the paper's family `j = 1, …, ℓ` is implicitly nonempty.) -/
theorem card_ge [Nonempty ι] (hF : BalancedRankOneFrame p r) (hd : 0 < d) :
    d ^ 2 + 1 ≤ Fintype.card ι := by
  set M : ι → Matrix (Fin d) (Fin d) ℝ := fun j ↦ rankOne (p j) (r j) with hM
  have hℓ : (Fintype.card ι : ℝ) ≠ 0 := by
    have := Fintype.card_pos (α := ι); positivity
  have hd' : (d : ℝ) ≠ 0 := by positivity
  -- the frame spans
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range M) := by
    intro X _
    have e := hF.tight X
    have : X = ((d : ℝ) ^ 2 / Fintype.card ι) • ∑ j, frobG (M j) X • M j := by
      rw [hM, e, smul_smul]
      field_simp
      simp
    rw [this]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_)
    exact Submodule.subset_span ⟨j, rfl⟩
  have hfin : Module.finrank ℝ (Matrix (Fin d) (Fin d) ℝ) = d ^ 2 := by
    rw [Module.finrank_matrix]; simp [sq]
  have hle : d ^ 2 ≤ Fintype.card ι := by
    have h1 := finrank_range_le_card (R := ℝ) M
    have h2 : (Set.range M).finrank ℝ = d ^ 2 := by
      rw [Set.finrank, ← hfin]
      rw [top_le_iff.1 hspan, finrank_top]
    omega
  rcases hle.lt_or_eq with hlt | heq
  · omega
  · exfalso
    have hli := linearIndependent_of_top_le_span_of_card_eq_finrank hspan (heq.symm.trans hfin.symm)
    obtain ⟨j⟩ := (inferInstance : Nonempty ι)
    have := Fintype.linearIndependent_iff.1 hli (fun _ ↦ 1) (by simpa [hM] using hF.balanced) j
    simp at this

lemma frobG_rankOne_self (p r : Fin d → ℝ) (hp : ∑ k, p k ^ 2 = 1) (hr : ∑ k, r k ^ 2 = 1) :
    frobG (rankOne p r) (rankOne p r) = 1 := by
  have : frobG (rankOne p r) (rankOne p r) = (∑ k, p k ^ 2) * ∑ l, r l ^ 2 := by
    simp only [frobG, rankOne_apply, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [this, hp, hr, one_mul]

/-- **Minimal frames are simplices** (supplement to `lem:brf`(a),(c)): in a balanced rank-one
frame of the minimal size `ℓ = d² + 1`, `⟨M_j, M_k⟩_F = −1/d²` for `j ≠ k`. -/
theorem inner_eq_of_card [DecidableEq ι] (hF : BalancedRankOneFrame p r) (hd : 0 < d)
    (hcard : Fintype.card ι = d ^ 2 + 1) {j k : ι} (hjk : j ≠ k) :
    frobG (rankOne (p j) (r j)) (rankOne (p k) (r k)) = -1 / (d : ℝ) ^ 2 := by
  set x : ι → ℝ := fun i ↦ frobG (rankOne (p i) (r i)) (rankOne (p k) (r k)) with hx
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have hxk : x k = 1 := frobG_rankOne_self _ _ (hF.unit_p k) (hF.unit_r k)
  have hsum : ∑ i, x i = 0 := by
    have := hF.sum_bilin (rankOne (p k) (r k))
    simpa [hx, frobG_rankOne] using this
  have hsq : ∑ i, x i ^ 2 = ((d : ℝ) ^ 2 + 1) / d ^ 2 := by
    have := hF.sum_bilin_mul (rankOne (p k) (r k)) (rankOne (p k) (r k))
    rw [frobG_rankOne_self _ _ (hF.unit_p k) (hF.unit_r k), hcard] at this
    simp only [hx, ← frobG_rankOne, sq] at this ⊢
    rw [this]; push_cast; ring
  have hsum' : ∑ i ∈ Finset.univ.erase k, x i = -1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hxk] at hsum; linarith
  have hsq' : ∑ i ∈ Finset.univ.erase k, x i ^ 2 = 1 / (d : ℝ) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hxk] at hsq
    field_simp at hsq ⊢; linarith
  have hcard' : ((Finset.univ.erase k).card : ℝ) = d ^ 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, hcard]; push_cast; ring
  have hzero : ∑ i ∈ Finset.univ.erase k, (x i + 1 / (d : ℝ) ^ 2) ^ 2 = 0 := by
    have e : ∀ i, (x i + 1 / (d : ℝ) ^ 2) ^ 2
        = x i ^ 2 + (2 / (d : ℝ) ^ 2) * x i + 1 / (d : ℝ) ^ 4 := fun i ↦ by ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      hsum', hsq', hcard']
    field_simp; ring
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (x i + 1 / (d : ℝ) ^ 2))).1
    hzero j (Finset.mem_erase.2 ⟨hjk, Finset.mem_univ j⟩)
  have h0 : x j + 1 / (d : ℝ) ^ 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  show x j = _
  linear_combination h0

/-- `R₁ (p rᵀ) R₂ᵀ = (R₁ p)(R₂ r)ᵀ`. -/
lemma rankOne_mulVec (R₁ R₂ : Matrix (Fin d) (Fin d) ℝ) (p r : Fin d → ℝ) :
    rankOne (R₁.mulVec p) (R₂.mulVec r) = R₁ * rankOne p r * R₂.transpose := by
  ext k l
  simp only [rankOne_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

lemma sum_sq_mulVec (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.transpose * R = 1) (p : Fin d → ℝ) :
    ∑ k, R.mulVec p k ^ 2 = ∑ k, p k ^ 2 := by
  have h1 : ∑ k, R.mulVec p k ^ 2 = (R.mulVec p) ⬝ᵥ (R.mulVec p) := by
    simp [dotProduct, sq]
  have h2 : ∑ k, p k ^ 2 = p ⬝ᵥ p := by simp [dotProduct, sq]
  rw [h1, h2, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.mulVec_transpose, hR,
    Matrix.transpose_one, Matrix.one_mulVec]

/-- **`lem:brf`(d)**: if `{M_j}` is a balanced rank-one frame, so is `{R₁ M_j R₂ᵀ}` for
`R₁, R₂ ∈ O(d)`. -/
theorem orthogonal (hF : BalancedRankOneFrame p r) {R₁ R₂ : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : R₁ ∈ Matrix.orthogonalGroup (Fin d) ℝ) (h₂ : R₂ ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    BalancedRankOneFrame (fun j ↦ R₁.mulVec (p j)) (fun j ↦ R₂.mulVec (r j)) := by
  have h₁' := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 h₁
  have h₁'' := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).1 h₁
  have h₂' := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 h₂
  have h₂'' := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).1 h₂
  refine ⟨fun j ↦ by rw [sum_sq_mulVec _ h₁', hF.unit_p j],
    fun j ↦ by rw [sum_sq_mulVec _ h₂', hF.unit_r j], ?_, fun X ↦ ?_⟩
  · simp only [rankOne_mulVec]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hF.balanced, Matrix.mul_zero, Matrix.zero_mul]
  · have e : ∀ j, frobG (R₁ * rankOne (p j) (r j) * R₂.transpose) X
        = frobG (rankOne (p j) (r j)) (R₁.transpose * X * R₂) := by
      intro j
      rw [frobG_comm, frobG_mul_right, Matrix.transpose_transpose, frobG_mul_left, frobG_comm,
        Matrix.mul_assoc]
    simp only [rankOne_mulVec, e]
    calc ∑ j, frobG (rankOne (p j) (r j)) (R₁.transpose * X * R₂) •
          (R₁ * rankOne (p j) (r j) * R₂.transpose)
        = R₁ * (∑ j, frobG (rankOne (p j) (r j)) (R₁.transpose * X * R₂) • rankOne (p j) (r j))
            * R₂.transpose := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = _ := by
          rw [hF.tight, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
            h₁'', Matrix.one_mul, Matrix.mul_assoc, h₂'', Matrix.mul_one]

end BalancedRankOneFrame

/-! ## `lem:brf`(b): product frames -/

/-- A **regular simplex** of `d + 1` unit vectors in `ℝ^d`: unit vectors with pairwise inner
products `−1/d`. (Such a simplex is automatically centred, `simplex_sum_eq_zero`.) -/
structure RegularSimplex (P : Fin (d + 1) → Fin d → ℝ) : Prop where
  unit : ∀ a, ∑ k, P a k ^ 2 = 1
  inner : ∀ a b, a ≠ b → ∑ k, P a k * P b k = -1 / d

namespace RegularSimplex

variable {P : Fin (d + 1) → Fin d → ℝ} (hP : RegularSimplex P)
include hP

lemma inner_eq (a b : Fin (d + 1)) :
    ∑ k, P a k * P b k = (if a = b then 1 + 1 / (d : ℝ) else 0) - 1 / d := by
  split_ifs with h
  · subst h; rw [← hP.unit a]; simp [sq]
  · rw [hP.inner a b h]; ring

/-- Used in the proof of `lem:brf`(b): a regular simplex of `d + 1` unit vectors is centred,
`Σ_a p_a = 0`. -/
theorem sum_eq_zero (hd : 0 < d) (k : Fin d) : ∑ a, P a k = 0 := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have hsq : ∑ k, (∑ a, P a k) ^ 2 = 0 := by
    have : ∀ k, (∑ a, P a k) ^ 2 = ∑ a, ∑ b, P a k * P b k := fun k ↦ by
      rw [sq, Finset.sum_mul_sum]
    simp only [this]
    rw [Finset.sum_comm]
    have : ∀ a : Fin (d + 1), ∑ k, ∑ b, P a k * P b k = ∑ b, ∑ k, P a k * P b k :=
      fun a ↦ Finset.sum_comm
    simp only [this, hP.inner_eq, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg (∑ a, P a k))).1 hsq k
    (Finset.mem_univ k)
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this

/-- Used in the proof of `lem:brf`(b): a centred regular simplex of `d + 1` unit vectors is a tight
frame with bound `(d+1)/d`:
`Σ_a p_a p_aᵀ = ((d+1)/d) I`. -/
theorem tight (hd : 0 < d) (k l : Fin d) :
    ∑ a, P a k * P a l = ((d + 1 : ℝ) / d) * (if k = l then 1 else 0) := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  set c : ℝ := (d + 1 : ℝ) / d with hc
  set T : Fin d → Fin d → ℝ := fun k l ↦ ∑ a, P a k * P a l with hT
  set E : Fin d → Fin d → ℝ := fun k l ↦ T k l - c * (if k = l then 1 else 0) with hE
  have hEsymm : ∀ k l, E k l = E l k := fun k l ↦ by
    simp only [hE, hT, mul_comm (P _ k), eq_comm (a := k)]
  -- `T p_b = c p_b`
  have hTP : ∀ b k, ∑ l, T k l * P b l = c * P b k := by
    intro b k
    simp only [hT, Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ a, ∑ l, P a k * P a l * P b l = P a k * ∑ l, P a l * P b l := fun a ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [this, hP.inner_eq, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_mul, hP.sum_eq_zero hd k,
      zero_mul, sub_zero, hc]
    field_simp
  have hEP : ∀ b k, ∑ l, E k l * P b l = 0 := by
    intro b k
    simp only [hE, sub_mul, Finset.sum_sub_distrib, hTP, mul_assoc, ite_mul, one_mul, zero_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  -- `T E = 0`, so `E² = −c E`
  have hTE : ∀ k m, ∑ l, T k l * E l m = 0 := by
    intro k m
    simp only [hT, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have : ∑ l, P a k * P a l * E l m = P a k * ∑ l, E m l * P a l := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by rw [hEsymm l m]; ring
    rw [this, hEP, mul_zero]
  have hEE : ∀ k m, ∑ l, E k l * E l m = -c * E k m := by
    intro k m
    have : ∀ l, E k l * E l m = T k l * E l m - c * ((if k = l then 1 else 0) * E l m) :=
      fun l ↦ by simp only [hE]; ring
    simp only [this, Finset.sum_sub_distrib, hTE, ← Finset.mul_sum, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  have htrE : ∑ k, E k k = 0 := by
    simp only [hE, hT, ite_true, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    simp only [← sq, hP.unit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, hc]
    push_cast
    field_simp
    ring
  have hsq : ∑ k, ∑ l, E k l ^ 2 = 0 := by
    have : ∀ k, ∑ l, E k l ^ 2 = -c * E k k := fun k ↦ by
      rw [← hEE k k]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [sq, hEsymm l k]
    simp only [this, ← Finset.mul_sum, htrE, mul_zero]
  have hzero : E k l = 0 := by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦
      Finset.sum_nonneg fun l _ ↦ sq_nonneg (E k l))).1 hsq k (Finset.mem_univ k)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦ sq_nonneg (E k l))).1 h1 l
      (Finset.mem_univ l)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  have : T k l - c * (if k = l then 1 else 0) = 0 := hzero
  simp only [hT] at this
  linarith

end RegularSimplex

/-- Columns of a square matrix with orthonormal rows are orthonormal. -/
lemma orthonormal_cols {r : Fin d → Fin d → ℝ}
    (hr : ∀ b b', ∑ k, r b k * r b' k = if b = b' then 1 else 0) (k l : Fin d) :
    ∑ b, r b k * r b l = if k = l then 1 else 0 := by
  have h1 : Matrix.of r * (Matrix.of r).transpose = 1 := by
    ext b b'; simp [Matrix.mul_apply, hr, Matrix.one_apply]
  have h2 : (Matrix.of r).transpose * Matrix.of r = 1 := mul_eq_one_comm.1 h1
  have := congrFun (congrFun h2 k) l
  simpa [Matrix.mul_apply, Matrix.one_apply] using this

/-- **`lem:brf`(b)** (product frames, general form): if each `{p^{(b)}_a}_{a=1}^{d+1}` is a
regular simplex of unit vectors in `ℝ^d` and `r_1, …, r_d` is an orthonormal basis, then
`{p^{(b)}_a r_bᵀ}_{(a,b)}` is a balanced rank-one frame of size `d(d+1)`. -/
theorem productFrame (hd : 0 < d) (P : Fin d → Fin (d + 1) → Fin d → ℝ)
    (hP : ∀ b, RegularSimplex (P b)) (r : Fin d → Fin d → ℝ)
    (hr : ∀ b b', ∑ k, r b k * r b' k = if b = b' then 1 else 0) :
    BalancedRankOneFrame (ι := Fin (d + 1) × Fin d) (fun ab ↦ P ab.2 ab.1) (fun ab ↦ r ab.2) := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  refine ⟨fun ab ↦ (hP ab.2).unit ab.1, fun ab ↦ by simpa [sq] using hr ab.2 ab.2, ?_, fun X ↦ ?_⟩
  · ext k l
    simp only [Matrix.sum_apply, rankOne_apply, Matrix.zero_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [← Finset.sum_mul, (hP b).sum_eq_zero hd k, zero_mul]
  · ext k l
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rankOne_apply, frobG,
      Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin]
    rw [Finset.sum_comm]
    have e : ∀ b : Fin d, ∑ a : Fin (d + 1), (∑ i, ∑ j, P b a i * r b j * X i j) *
        (P b a k * r b l) = ∑ j, X k j * r b j * r b l * ((d + 1 : ℝ) / d) := by
      intro b
      have : ∀ a : Fin (d + 1), (∑ i, ∑ j, P b a i * r b j * X i j) * (P b a k * r b l)
          = ∑ i, ∑ j, X i j * r b j * r b l * (P b a i * P b a k) := fun a ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp only [this]
      rw [Finset.sum_comm]
      have : ∀ i : Fin d, ∑ a : Fin (d + 1), ∑ j, X i j * r b j * r b l * (P b a i * P b a k)
          = ∑ j, X i j * r b j * r b l * ∑ a, P b a i * P b a k := fun i ↦ by
        rw [Finset.sum_comm]; simp only [Finset.mul_sum]
      simp only [this, (hP b).tight hd, mul_ite, mul_zero, mul_one]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [mul_comm]
    simp only [e]
    rw [Finset.sum_comm]
    have : ∀ j : Fin d, ∑ b : Fin d, X k j * r b j * r b l * ((d + 1 : ℝ) / d)
        = X k j * ((d + 1 : ℝ) / d) * ∑ b, r b j * r b l := fun j ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [this, orthonormal_cols hr, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    push_cast
    field_simp

/-- **`lem:brf`(b)** (product frames): for one regular simplex `{p_a}` and an orthonormal basis
`{r_b}`, `{p_a r_bᵀ}` is a balanced rank-one frame of size `d(d+1)`. -/
theorem productFrame' (hd : 0 < d) (P : Fin (d + 1) → Fin d → ℝ) (hP : RegularSimplex P)
    (r : Fin d → Fin d → ℝ) (hr : ∀ b b', ∑ k, r b k * r b' k = if b = b' then 1 else 0) :
    BalancedRankOneFrame (ι := Fin (d + 1) × Fin d) (fun ab ↦ P ab.1) (fun ab ↦ r ab.2) :=
  productFrame hd (fun _ ↦ P) (fun _ ↦ hP) r hr

/-! ## `lem:brf`(c): the pentagon frame (`d = 2`) -/

/-- **`lem:brf`(c)**: for `d = 2`, `M_j = e(α + jπ/5) e(β + 3jπ/5)ᵀ`, `j = 0, …, 4`, is a balanced
rank-one frame of size `5`. -/
theorem pentagonFrame (α β : ℝ) : BalancedRankOneFrame (pvec α) (rvec β) := by
  have hbil : ∀ (P Q : Fin 2 → ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ), bilin P X Q = bil P X Q :=
    fun _ _ _ ↦ rfl
  -- the elementary matrix `E_{kl}`
  set E : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun k l ↦ Matrix.of fun i j ↦ if i = k ∧ j = l then 1 else 0 with hE
  have hbilE : ∀ (P Q : Fin 2 → ℝ) k l, bil P (E k l) Q = P k * Q l := by
    intro P Q k l
    fin_cases k <;> fin_cases l <;> simp [bil, hE, Fin.sum_univ_two]
  have hfrobE : ∀ (X : Matrix (Fin 2) (Fin 2) ℝ) k l, frob X (E k l) = X k l := by
    intro X k l
    fin_cases k <;> fin_cases l <;> simp [frob, hE, Fin.sum_univ_two]
  refine ⟨fun j ↦ by rw [Fin.sum_univ_two]; exact ev_norm _,
    fun j ↦ by rw [Fin.sum_univ_two]; exact ev_norm _, ?_, fun X ↦ ?_⟩
  · ext k l
    have := (simplex_sums α β (E k l) (E k l)).1
    simp only [hbilE] at this
    simpa [Matrix.sum_apply, rankOne_apply] using this
  · ext k l
    have := (simplex_sums α β X (E k l)).2
    simp only [hbilE, hfrobE] at this
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rankOne_apply, frobG_rankOne,
      hbil, Fintype.card_fin]
    rw [this]
    norm_num

/-- **`lem:brf`(c)**, the simplex: the five matrices of the pentagon frame have
`⟨M_j, M_k⟩_F = −1/4` for `j ≠ k`, i.e. they form a regular simplex of unit vectors in
`M₂(ℝ) ≅ ℝ⁴` (`frobG_rankOne_self`: unit norm); the frame has the minimal size `5 = d² + 1`. -/
theorem pentagon_inner (α β : ℝ) {j k : Fin 5} (hjk : j ≠ k) :
    frobG (rankOne (pvec α j) (rvec β j)) (rankOne (pvec α k) (rvec β k)) = -1 / 4 := by
  have := (pentagonFrame α β).inner_eq_of_card (by norm_num) (by simp) hjk
  rw [this]; norm_num

end General

end O56

end MAIS05
