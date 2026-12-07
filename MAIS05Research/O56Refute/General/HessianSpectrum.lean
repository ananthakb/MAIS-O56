module

public import MAIS05Research.O56Refute.General.Hessian
public import MAIS05Research.O56Refute.General.Nuclear

/-!
# Beyond `S₃`, part 9: the per-neuron Hessian spectrum (`prop:Hgen`), matrix level

Paper: `paper/o56.tex`, §9 `prop:Hgen` ("Hessian spectrum") and its proof in Appendix F.

Work on `M_d(ℝ)³` (`Trip d`) with the Frobenius inner product `inner3`. For unit vectors `p, q, r`
let `N = (p qᵀ, q rᵀ, p rᵀ)` (`Nuclear.normingMap p q r`; a neuron of `θ(𝓕)` is `κ N` in
matrix coordinates). The trilinear form `T(X,Y,Z) = tr(XYZᵀ)` (`Nuclear.matMul`) has, at `N`, the
Hessian operator `adjOp N` (`inner3_adjOp`, `matMul_line`: it is the second derivative of `T` at
`N`), and the per-neuron block of the Lagrangian Hessian is `hessOp N = 2I − 2·adjOp N` (the
bridge to the network is `General/HessianBlock.lean`). The paper's proof writes `adjOp N` as the adjacency matrix of a graph in
orthonormal bases completing `p, q, r`; here the four eigenspaces are given coordinate-free:

* `scalSpace = ℝ N` (the triangle's top vector, eigenvalue `−2`),
* `gaugeSpace = {(x qᵀ + p yᵀ, y rᵀ + q zᵀ, x rᵀ + p zᵀ) : x ⊥ p, y ⊥ q, z ⊥ r}` (the symmetric
  edge vectors, eigenvalue `0`), equal to `Nuclear.normingTangent p q r` and to
  `Nuclear.gaugeAt (κ N)` for `κ ≠ 0` (`coe_gaugeSpace`, `gaugeAt_eq_gaugeSpace`),
* `fourSpace` = antisymmetric edge vectors plus the triangle's `{(aP, bQ, cR) : a + b + c = 0}`
  (eigenvalue `4`),
* `twoSpace = {(X,Y,Z) : pᵀX = 0, Xq = 0, qᵀY = 0, Yr = 0, pᵀZ = 0, Zr = 0}` (the `3(d−1)²`
  isolated vertices, eigenvalue `2`).

Main result `hessOp_spectrum`: `Module.End.eigenspace (hessOp N) μ` equals these subspaces for
`μ = −2, 0, 4, 2`, is `⊥` for every other `μ`, and the dimensions are `1, 3(d−1), 3d−1, 3(d−1)²`.
`inner3_hessOp_symm`: `hessOp N` is self-adjoint for `inner3`; the four spaces are mutually
orthogonal (`orth_*`) and span (`decomp`, `sup_four_eq_top`). Block bounds: `hessOp_ge_two`
(`⟪hessOp N h, h⟫ ≥ 2‖h‖²` for `h ⊥ ℝN ⊕ gauge`), `hessOp_nonneg` (`≥ 0` for `h ⊥ N`).
Link to `General/Nuclear.lean`: `coe_gaugeSpace` (`gaugeSpace = normingTangent`),
`gaugeAt_eq_gaugeSpace`, `dangerAt_eq_sup` (`Nuclear.dangerAt (κN) = ℝN ⊕ gaugeSpace`),
`finrank_dangerSpace` (`= 3d − 2`).

Differences from the paper's proof: no orthonormal bases completing `p, q, r` are chosen; the
eigenspaces are described coordinate-free and their dimensions computed from injective
parametrisations (`twoSpace` by complement). The network statements, and the full list of
differences from the paper's statement, are in `General/HessianBlock.lean`.
-/

@[expose] public noncomputable section

open Finset Matrix

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

namespace General

open Nuclear (Mat Vec frobInner frobB matMul normingMap normingDiff normingTangent gaugeAt
  dangerAt IsSkew)

variable {d : ℕ}

/-- `M_d(ℝ)³`, the matrix coordinates `(X, Y, Z)` of one neuron's `V_{[ρ]}³` component. -/
abbrev Trip (d : ℕ) : Type := Mat d × Mat d × Mat d

/-! ## The Frobenius inner product on `M_d(ℝ)³` -/

/-- The Frobenius inner product on `M_d(ℝ)³`:
`⟪(X,Y,Z), (X',Y',Z')⟫ = ⟨X,X'⟩_F + ⟨Y,Y'⟩_F + ⟨Z,Z'⟩_F`. -/
def inner3 : Trip d →ₗ[ℝ] Trip d →ₗ[ℝ] ℝ :=
  (frobB d).compl₁₂ (LinearMap.fst ℝ _ _) (LinearMap.fst ℝ _ _)
  + (frobB d).compl₁₂ ((LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _))
      ((LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _))
  + (frobB d).compl₁₂ ((LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _))
      ((LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _))

/-- Unfolding `inner3`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma inner3_apply (h k : Trip d) :
    inner3 h k = frobInner h.1 k.1 + frobInner h.2.1 k.2.1 + frobInner h.2.2 k.2.2 := rfl

/-- Symmetry of the Frobenius inner product on `M_d(ℝ)³`. (Used in the proof of `prop:Hgen`
("Hessian spectrum").) -/
lemma inner3_comm (h k : Trip d) : inner3 h k = inner3 k h := by
  simp only [inner3_apply, Nuclear.frobInner_comm h.1, Nuclear.frobInner_comm h.2.1,
    Nuclear.frobInner_comm h.2.2]

/-- `‖X‖_F = 0 ⇒ X = 0`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma frobInner_self_eq_zero {X : Mat d} (h : frobInner X X = 0) : X = 0 := by
  rw [Nuclear.frobInner_eq_sum_pair] at h
  have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ mul_self_nonneg (X a.1 a.2))).1 h
  ext i j
  exact mul_self_eq_zero.1 (h' (i, j) (Finset.mem_univ _))

/-- `⟪h, h⟫ ≥ 0`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma inner3_self_nonneg (h : Trip d) : 0 ≤ inner3 h h := by
  rw [inner3_apply]
  have := Nuclear.frobInner_self_nonneg h.1
  have := Nuclear.frobInner_self_nonneg h.2.1
  have := Nuclear.frobInner_self_nonneg h.2.2
  linarith

/-- Definiteness: `⟪h, h⟫ = 0 ⇒ h = 0`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma inner3_self_eq_zero {h : Trip d} (h0 : inner3 h h = 0) : h = 0 := by
  rw [inner3_apply] at h0
  have h1 := Nuclear.frobInner_self_nonneg h.1
  have h2 := Nuclear.frobInner_self_nonneg h.2.1
  have h3 := Nuclear.frobInner_self_nonneg h.2.2
  have e1 : h.1 = 0 := frobInner_self_eq_zero (by linarith)
  have e2 : h.2.1 = 0 := frobInner_self_eq_zero (by linarith)
  have e3 : h.2.2 = 0 := frobInner_self_eq_zero (by linarith)
  exact Prod.ext e1 (Prod.ext e2 e3)

/-- `dim M_d(ℝ)³ = 3d²`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma finrank_trip : Module.finrank ℝ (Trip d) = 3 * d ^ 2 := by
  simp only [Module.finrank_prod, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]
  ring

/-! ## The Hessian of `tr(XYZᵀ)` and the per-neuron Hessian operator -/

/-- The Hessian operator of `T(X,Y,Z) = tr(XYZᵀ)` at `N = (X,Y,Z)`:
`(A,B,C) ↦ (Z Bᵀ + C Yᵀ, Aᵀ Z + Xᵀ C, X B + A Y)` (the gradient of `D²T_N[(A,B,C), ·]`). In the
orthonormal bases of the paper's proof it is the adjacency matrix `Adj` (times `|N|`). -/
def adjOp (N : Trip d) : Module.End ℝ (Trip d) where
  toFun h := (N.2.2 * h.2.1ᵀ + h.2.2 * N.2.1ᵀ, h.1ᵀ * N.2.2 + N.1ᵀ * h.2.2,
    N.1 * h.2.1 + h.1 * N.2.1)
  map_add' h k := by
    simp only [Prod.fst_add, Prod.snd_add, transpose_add, Matrix.mul_add, Matrix.add_mul,
      Prod.mk_add_mk]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> abel
  map_smul' c h := by
    simp only [Prod.smul_fst, Prod.smul_snd, transpose_smul, Matrix.mul_smul, Matrix.smul_mul,
      RingHom.id_apply, Prod.smul_mk, smul_add]

/-- Unfolding `adjOp`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma adjOp_apply (N h : Trip d) :
    adjOp N h = (N.2.2 * h.2.1ᵀ + h.2.2 * N.2.1ᵀ, h.1ᵀ * N.2.2 + N.1ᵀ * h.2.2,
      N.1 * h.2.1 + h.1 * N.2.1) := rfl

/-- `adjOp` is linear in the base point: `adjOp (c N) = c · adjOp N`. (Used in the proof of
`prop:Hgen` ("Hessian spectrum").) -/
lemma adjOp_smul_left (c : ℝ) (N h : Trip d) : adjOp (c • N) h = c • adjOp N h := by
  simp only [adjOp_apply, Prod.smul_fst, Prod.smul_snd, transpose_smul, Matrix.mul_smul,
    Matrix.smul_mul, Prod.smul_mk, smul_add]

/-- **The per-neuron Hessian block of `prop:Hgen`**, in matrix coordinates:
`hessOp N = 2 I − 2 adjOp N`, i.e. `H = 2I − 2 Adj` of the paper's proof. -/
def hessOp (N : Trip d) : Module.End ℝ (Trip d) := 2 • LinearMap.id - 2 • adjOp N

/-- Unfolding `hessOp`: `hessOp N h = 2h − 2·adjOp N h`. (Used in the proof of `prop:Hgen` ("Hessian
spectrum").) -/
lemma hessOp_apply (N h : Trip d) : hessOp N h = (2 : ℝ) • h - (2 : ℝ) • adjOp N h := by
  simp only [hessOp, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
  rw [ofNat_smul_eq_nsmul (R := ℝ), ofNat_smul_eq_nsmul (R := ℝ)]

/-- Additivity of the Frobenius product in the first argument. (Used in the proof of `prop:Hgen`
("Hessian spectrum").) -/
lemma frobInner_add_left (X X' Y : Mat d) :
    frobInner (X + X') Y = frobInner X Y + frobInner X' Y := (frobB d).map_add₂ X X' Y

/-- Additivity of the Frobenius product in the second argument. (Used in the proof of `prop:Hgen`
("Hessian spectrum").) -/
lemma frobInner_add_right (X Y Y' : Mat d) :
    frobInner X (Y + Y') = frobInner X Y + frobInner X Y' := (frobB d X).map_add Y Y'

/-- Homogeneity of the Frobenius product in the first argument. (Used in the proof of `prop:Hgen`
("Hessian spectrum").) -/
lemma frobInner_smul_left (c : ℝ) (X Y : Mat d) :
    frobInner (c • X) Y = c * frobInner X Y := (frobB d).map_smul₂ c X Y

/-- Homogeneity of the Frobenius product in the second argument. (Used in the proof of `prop:Hgen`
("Hessian spectrum").) -/
lemma frobInner_smul_right (c : ℝ) (X Y : Mat d) :
    frobInner X (c • Y) = c * frobInner X Y := (frobB d X).map_smul c Y

/-- `⟨−X, Y⟩_F = −⟨X, Y⟩_F`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma frobInner_neg_left (X Y : Mat d) : frobInner (-X) Y = -frobInner X Y :=
  (frobB d).map_neg₂ X Y

/-- `⟨X, −Y⟩_F = −⟨X, Y⟩_F`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma frobInner_neg_right (X Y : Mat d) : frobInner X (-Y) = -frobInner X Y :=
  (frobB d X).map_neg Y

/-- `⟨X − X', Y⟩_F = ⟨X, Y⟩_F − ⟨X', Y⟩_F`.
(Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma frobInner_sub_left (X X' Y : Mat d) :
    frobInner (X - X') Y = frobInner X Y - frobInner X' Y := (frobB d).map_sub₂ X X' Y

/-- `⟨X, Y − Y'⟩_F = ⟨X, Y⟩_F − ⟨X, Y'⟩_F`.
(Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma frobInner_sub_right (X Y Y' : Mat d) :
    frobInner X (Y - Y') = frobInner X Y - frobInner X Y' := (frobB d X).map_sub Y Y'

/-- `⟨0, Y⟩_F = 0`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma frobInner_zero_left (Y : Mat d) : frobInner 0 Y = 0 := (frobB d).map_zero₂ Y

/-- `⟨X, 0⟩_F = 0`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma frobInner_zero_right (X : Mat d) : frobInner X 0 = 0 := (frobB d X).map_zero

/-- `⟨Z Bᵀ, A⟩_F = ⟨A B, Z⟩_F`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma frobInner_mul_transpose_left (Z B A : Mat d) :
    frobInner (Z * Bᵀ) A = frobInner (A * B) Z := by
  rw [← Nuclear.frobInner_mul_right', Nuclear.frobInner_comm]

/-- `⟨Aᵀ Z, B⟩_F = ⟨A B, Z⟩_F`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma frobInner_transpose_mul_left (A Z B : Mat d) :
    frobInner (Aᵀ * Z) B = frobInner (A * B) Z := by
  rw [← Nuclear.frobInner_mul_right, Nuclear.frobInner_comm]

/-- `⟪adjOp N h, k⟫ = D²T_N[h, k]`, the polarized second derivative of `T = tr(XYZᵀ)` at `N`. -/
lemma inner3_adjOp (N h k : Trip d) :
    inner3 (adjOp N h) k
      = matMul d k.1 h.2.1 N.2.2 + matMul d k.1 N.2.1 h.2.2 + matMul d h.1 k.2.1 N.2.2
        + matMul d N.1 k.2.1 h.2.2 + matMul d N.1 h.2.1 k.2.2 + matMul d h.1 N.2.1 k.2.2 := by
  simp only [inner3_apply, adjOp_apply, Nuclear.matMul_eq_frobInner, frobInner_add_left,
    frobInner_mul_transpose_left, frobInner_transpose_mul_left]
  ring

/-- `adjOp N` is self-adjoint for the Frobenius inner product. -/
lemma inner3_adjOp_symm (N h k : Trip d) : inner3 (adjOp N h) k = inner3 h (adjOp N k) := by
  rw [inner3_adjOp, inner3_comm h, inner3_adjOp]; ring

/-- `hessOp N` is self-adjoint for the Frobenius inner product. -/
lemma inner3_hessOp_symm (N h k : Trip d) : inner3 (hessOp N h) k = inner3 h (hessOp N k) := by
  simp only [hessOp_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, inner3_adjOp_symm]

/-- `adjOp N` is the Hessian of `T(X,Y,Z) = tr(XYZᵀ)` at `N`: along a line,
`T(N + t h) = T(N) + t DT_N[h] + (t²/2) ⟪adjOp N h, h⟫ + t³ T(h)` exactly. -/
lemma matMul_line (N h : Trip d) (t : ℝ) :
    matMul d (N.1 + t • h.1) (N.2.1 + t • h.2.1) (N.2.2 + t • h.2.2)
      = matMul d N.1 N.2.1 N.2.2
        + t * (matMul d h.1 N.2.1 N.2.2 + matMul d N.1 h.2.1 N.2.2 + matMul d N.1 N.2.1 h.2.2)
        + t ^ 2 * (inner3 (adjOp N h) h / 2) + t ^ 3 * matMul d h.1 h.2.1 h.2.2 := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    inner3_adjOp]
  ring

/-! ## Vector algebra -/

/-- `(x yᵀ) z = (y·z) x`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma vmv_mulVec (x y z : Vec d) : vecMulVec x y *ᵥ z = (y ⬝ᵥ z) • x := by
  rw [vecMulVec_mulVec, op_smul_eq_smul]

/-- `(a bᵀ)(c eᵀ) = (b·c) a eᵀ`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma vmv_mul_vmv (a b c e : Vec d) :
    vecMulVec a b * vecMulVec c e = (b ⬝ᵥ c) • vecMulVec a e := by
  rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]

/-- `⟨X, a bᵀ⟩_F = aᵀ X b`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma frobInner_vecMulVec_right (X : Mat d) (a b : Vec d) :
    frobInner X (vecMulVec a b) = a ⬝ᵥ (X *ᵥ b) := by
  rw [Nuclear.frobInner_comm, Nuclear.frobInner_vecMulVec_left]

/-- The linear functional `v ↦ v · p`. -/
def dotL (p : Vec d) : Vec d →ₗ[ℝ] ℝ where
  toFun v := v ⬝ᵥ p
  map_add' x y := add_dotProduct x y p
  map_smul' c x := by simp [smul_dotProduct]

/-- The hyperplane `p^⊥ = {v : v · p = 0}`. -/
def perp (p : Vec d) : Submodule ℝ (Vec d) := LinearMap.ker (dotL p)

/-- Membership in `p^⊥`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma mem_perp {p v : Vec d} : v ∈ perp p ↔ v ⬝ᵥ p = 0 := LinearMap.mem_ker

/-- `dim p^⊥ = d − 1` for a unit vector `p`. (Used in the proof of `prop:Hgen` ("Hessian
spectrum").) -/
lemma finrank_perp {p : Vec d} (hp : p ⬝ᵥ p = 1) : Module.finrank ℝ (perp p) = d - 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (dotL p)
  have hr : LinearMap.range (dotL p) = ⊤ :=
    LinearMap.range_eq_top.2 fun t ↦ ⟨t • p, by simp [dotL, hp]⟩
  rw [hr, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
  rw [perp]; omega

/-- A unit vector exists only if `d ≥ 1`.
(Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma one_le_d_of_unit {p : Vec d} (hp : p ⬝ᵥ p = 1) : 1 ≤ d := by
  rcases Nat.eq_zero_or_pos d with rfl | h
  · simp [dotProduct] at hp
  · exact h

/-! ## The four eigenspaces -/

section Spaces

variable (p q r : Vec d)

/-- The scaling line `ℝ N`, `N = (p qᵀ, q rᵀ, p rᵀ)`. -/
def scalSpace : Submodule ℝ (Trip d) := ℝ ∙ normingMap p q r

/-- `(x, y, z) ↦ (x qᵀ + p yᵀ, y rᵀ + q zᵀ, x rᵀ + p zᵀ)` on `p^⊥ × q^⊥ × r^⊥`. -/
def gaugeMap : (perp p × perp q × perp r) →ₗ[ℝ] Trip d where
  toFun t := normingDiff p q r t.1 t.2.1 t.2.2
  map_add' s t := by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, normingDiff, add_vecMulVec,
      vecMulVec_add, Prod.mk_add_mk]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> abel
  map_smul' c t := by
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, normingDiff, smul_vecMulVec,
      vecMulVec_smul, RingHom.id_apply, Prod.smul_mk, smul_add]

/-- **The gauge directions** (eigenvalue `0`): `{(x qᵀ + p yᵀ, y rᵀ + q zᵀ, x rᵀ + p zᵀ) :
x ⊥ p, y ⊥ q, z ⊥ r}`, the infinitesimal rotations of `p, q, r` (`gaugeAt_eq_gaugeSpace`). -/
def gaugeSpace : Submodule ℝ (Trip d) := LinearMap.range (gaugeMap p q r)

/-- The vector `(x qᵀ + p yᵀ + a p qᵀ, −y rᵀ + q zᵀ + b q rᵀ, −x rᵀ − p zᵀ + c p rᵀ)`. -/
def fourVec (x y z : Vec d) (a b c : ℝ) : Trip d :=
  (vecMulVec x q + vecMulVec p y + a • vecMulVec p q,
    -vecMulVec y r + vecMulVec q z + b • vecMulVec q r,
    -vecMulVec x r - vecMulVec p z + c • vecMulVec p r)

/-- `(x, y, z, a, b) ↦ fourVec x y z a b (−a−b)` on `p^⊥ × q^⊥ × r^⊥ × ℝ × ℝ`. -/
def fourMap : (perp p × perp q × perp r × ℝ × ℝ) →ₗ[ℝ] Trip d where
  toFun t := fourVec p q r t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 (-(t.2.2.2.1 + t.2.2.2.2))
  map_add' s t := by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, fourVec, add_vecMulVec,
      vecMulVec_add, Prod.mk_add_mk, add_smul, neg_add]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> module
  map_smul' c t := by
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, fourVec, smul_vecMulVec,
      vecMulVec_smul, RingHom.id_apply, Prod.smul_mk, smul_eq_mul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> module

/-- **The eigenvalue-`4` space**: the antisymmetric edge vectors
`(p yᵀ, −y rᵀ, 0)`, `(x qᵀ, 0, −x rᵀ)`, `(0, q zᵀ, −p zᵀ)` (`x ⊥ p`, `y ⊥ q`, `z ⊥ r`) and the
triangle vectors `(a p qᵀ, b q rᵀ, c p rᵀ)` with `a + b + c = 0`. -/
def fourSpace : Submodule ℝ (Trip d) := LinearMap.range (fourMap p q r)

/-- **The eigenvalue-`2` space** (the isolated vertices `X_{xy}, Y_{yz}, Z_{xz}`, `x, y, z ≥ 2`, in
orthonormal bases with first vectors `p, q, r`): `pᵀX = 0, Xq = 0, qᵀY = 0, Yr = 0, pᵀZ = 0,
Zr = 0`. -/
def twoSpace : Submodule ℝ (Trip d) where
  carrier := {h | p ᵥ* h.1 = 0 ∧ h.1 *ᵥ q = 0 ∧ q ᵥ* h.2.1 = 0 ∧ h.2.1 *ᵥ r = 0 ∧
    p ᵥ* h.2.2 = 0 ∧ h.2.2 *ᵥ r = 0}
  add_mem' := by
    rintro h k ⟨h1, h2, h3, h4, h5, h6⟩ ⟨k1, k2, k3, k4, k5, k6⟩
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, vecMul_add, add_mulVec, h1, h2, h3,
      h4, h5, h6, k1, k2, k3, k4, k5, k6, add_zero, and_self]
  zero_mem' := by simp
  smul_mem' c h := by
    rintro ⟨h1, h2, h3, h4, h5, h6⟩
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, vecMul_smul, smul_mulVec,
      h1, h2, h3, h4, h5, h6, smul_zero, and_self]

end Spaces

/-! ## Eigenvector relations -/

section Eigen

variable {p q r : Vec d} (hp : p ⬝ᵥ p = 1) (hq : q ⬝ᵥ q = 1) (hr : r ⬝ᵥ r = 1)
include hp hq hr

/-- The triangle's top vector: `adjOp N N = 2 N`. -/
lemma adjOp_normingMap :
    adjOp (normingMap p q r) (normingMap p q r) = (2 : ℝ) • normingMap p q r := by
  simp only [adjOp_apply, normingMap, transpose_vecMulVec, vmv_mul_vmv, hp, hq, hr, one_smul,
    Prod.smul_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> module

/-- The symmetric edge vectors: `adjOp N g = g` for `g` in the gauge space. -/
lemma adjOp_normingDiff {x y z : Vec d} (hx : x ⬝ᵥ p = 0) (hy : y ⬝ᵥ q = 0) (hz : z ⬝ᵥ r = 0) :
    adjOp (normingMap p q r) (normingDiff p q r x y z) = normingDiff p q r x y z := by
  have hx' : p ⬝ᵥ x = 0 := by rw [dotProduct_comm]; exact hx
  have hy' : q ⬝ᵥ y = 0 := by rw [dotProduct_comm]; exact hy
  have hz' : r ⬝ᵥ z = 0 := by rw [dotProduct_comm]; exact hz
  simp only [adjOp_apply, normingMap, normingDiff, transpose_add, transpose_vecMulVec,
    Matrix.mul_add, Matrix.add_mul, vmv_mul_vmv, hp, hq, hr, hx, hy, hz, hx', hy', hz', one_smul,
    zero_smul, add_zero, zero_add]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> abel

/-- The antisymmetric edge vectors and the centred triangle vectors: `adjOp N g = −g`. -/
lemma adjOp_fourVec {x y z : Vec d} (hx : x ⬝ᵥ p = 0) (hy : y ⬝ᵥ q = 0) (hz : z ⬝ᵥ r = 0)
    {a b c : ℝ} (habc : a + b + c = 0) :
    adjOp (normingMap p q r) (fourVec p q r x y z a b c) = -fourVec p q r x y z a b c := by
  have hx' : p ⬝ᵥ x = 0 := by rw [dotProduct_comm]; exact hx
  have hy' : q ⬝ᵥ y = 0 := by rw [dotProduct_comm]; exact hy
  have hz' : r ⬝ᵥ z = 0 := by rw [dotProduct_comm]; exact hz
  have hc : c = -a - b := by linarith
  subst hc
  simp only [adjOp_apply, normingMap, fourVec, transpose_add, transpose_neg,
    transpose_smul, transpose_vecMulVec, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, vmv_mul_vmv,
    hp, hq, hr, hx, hy, hz, hx', hy', hz', one_smul, zero_smul, add_zero, zero_add,
    neg_zero, sub_zero, Prod.neg_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> module

omit hp hq hr in
/-- The isolated vertices: `adjOp N g = 0` on `twoSpace`. -/
lemma adjOp_two {h : Trip d} (hh : h ∈ twoSpace p q r) : adjOp (normingMap p q r) h = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hh
  simp only [adjOp_apply, normingMap, transpose_vecMulVec, mul_vecMulVec, vecMulVec_mul,
    vecMul_transpose, mulVec_transpose, h1, h2, h3, h4, h5, h6, vecMulVec_zero, zero_vecMulVec,
    add_zero, Prod.mk_zero_zero]

/-- Eigenvalue `−2` on `ℝ N` (the scaling).
(Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma hessOp_scal {h : Trip d} (hh : h ∈ scalSpace p q r) :
    hessOp (normingMap p q r) h = (-2 : ℝ) • h := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hh
  rw [hessOp_apply, map_smul, adjOp_normingMap hp hq hr, smul_comm c (2 : ℝ), smul_smul,
    smul_smul, smul_smul, ← sub_smul]
  congr 1; ring

/-- Eigenvalue `0` on the gauge directions.
(Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma hessOp_gauge {h : Trip d} (hh : h ∈ gaugeSpace p q r) :
    hessOp (normingMap p q r) h = (0 : ℝ) • h := by
  obtain ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩, rfl⟩ := hh
  simp only [gaugeMap, LinearMap.coe_mk, AddHom.coe_mk, hessOp_apply]
  rw [adjOp_normingDiff hp hq hr (mem_perp.1 hx) (mem_perp.1 hy) (mem_perp.1 hz), sub_self,
    zero_smul]

/-- Eigenvalue `4` on `fourSpace`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma hessOp_four {h : Trip d} (hh : h ∈ fourSpace p q r) :
    hessOp (normingMap p q r) h = (4 : ℝ) • h := by
  obtain ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩, a, b⟩, rfl⟩ := hh
  simp only [fourMap, LinearMap.coe_mk, AddHom.coe_mk, hessOp_apply]
  rw [adjOp_fourVec hp hq hr (mem_perp.1 hx) (mem_perp.1 hy) (mem_perp.1 hz) (by ring), smul_neg,
    sub_neg_eq_add, ← add_smul]
  norm_num

omit hp hq hr in
/-- Eigenvalue `2` on `twoSpace`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma hessOp_two {h : Trip d} (hh : h ∈ twoSpace p q r) :
    hessOp (normingMap p q r) h = (2 : ℝ) • h := by
  rw [hessOp_apply, adjOp_two hh, smul_zero, sub_zero]

end Eigen

/-! ## Mutual orthogonality -/

/-- `U ⟂ V` for the Frobenius inner product. -/
def Orth3 (U V : Submodule ℝ (Trip d)) : Prop := ∀ h ∈ U, ∀ k ∈ V, inner3 h k = 0

/-- Orthogonality of subspaces is symmetric. (Used in the proof of `prop:Hgen` ("Hessian
spectrum").) -/
lemma Orth3.symm {U V : Submodule ℝ (Trip d)} (h : Orth3 U V) : Orth3 V U :=
  fun x hx y hy ↦ by rw [inner3_comm]; exact h y hy x hx

/-- Orthogonality passes to sums of subspaces. (Used in the proof of `prop:Hgen` ("Hessian
spectrum").) -/
lemma Orth3.sup_left {U V W : Submodule ℝ (Trip d)} (hU : Orth3 U W) (hV : Orth3 V W) :
    Orth3 (U ⊔ V) W := by
  intro x hx y hy
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add, LinearMap.add_apply, hU u hu y hy, hV v hv y hy, add_zero]

/-- Orthogonal subspaces meet in `0`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma Orth3.inf_eq_bot {U V : Submodule ℝ (Trip d)} (h : Orth3 U V) : U ⊓ V = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx ↦ inner3_self_eq_zero (h x hx.1 x hx.2)

/-- Dimension of a sum of orthogonal subspaces. (Used in the proof of `prop:Hgen` ("Hessian
spectrum").) -/
lemma Orth3.finrank_sup {U V : Submodule ℝ (Trip d)} (h : Orth3 U V) :
    Module.finrank ℝ (U ⊔ V : Submodule ℝ (Trip d))
      = Module.finrank ℝ U + Module.finrank ℝ V := by
  have := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [h.inf_eq_bot, finrank_bot] at this
  omega

section Orth

variable {p q r : Vec d} (hp : p ⬝ᵥ p = 1) (hq : q ⬝ᵥ q = 1) (hr : r ⬝ᵥ r = 1)

/-- Vectors whose components have the form `a₁ qᵀ + p b₁ᵀ`, `a₂ rᵀ + q b₂ᵀ`, `a₃ rᵀ + p b₃ᵀ`
are orthogonal to `twoSpace`. -/
lemma inner3_cross_two {k : Trip d} (hk : k ∈ twoSpace p q r) (a₁ b₁ a₂ b₂ a₃ b₃ : Vec d) :
    inner3 (vecMulVec a₁ q + vecMulVec p b₁, vecMulVec a₂ r + vecMulVec q b₂,
      vecMulVec a₃ r + vecMulVec p b₃) k = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hk
  simp only [inner3_apply, frobInner_add_left, Nuclear.frobInner_vecMulVec_left, h2, h4, h6,
    dotProduct_zero, zero_add]
  simp only [dotProduct_mulVec, h1, h3, h5, zero_dotProduct, add_zero]

include hp hq hr

/-- `ℝ N ⟂ twoSpace`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma orth_scal_two : Orth3 (scalSpace p q r) (twoSpace p q r) := by
  intro h hh k hk
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hh
  have := inner3_cross_two hk (c • p) 0 (c • q) 0 (c • p) 0
  simpa [normingMap, smul_vecMulVec, vecMulVec_zero] using this

/-- `gaugeSpace ⟂ twoSpace`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma orth_gauge_two : Orth3 (gaugeSpace p q r) (twoSpace p q r) := by
  rintro _ ⟨⟨⟨x, -⟩, ⟨y, -⟩, ⟨z, -⟩⟩, rfl⟩ k hk
  exact inner3_cross_two hk x y y z x z

/-- `fourSpace ⟂ twoSpace`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma orth_four_two : Orth3 (fourSpace p q r) (twoSpace p q r) := by
  rintro _ ⟨⟨⟨x, -⟩, ⟨y, -⟩, ⟨z, -⟩, a, b⟩, rfl⟩ k hk
  have := inner3_cross_two hk (x + a • p) y (-y + b • q) z (-x + (-(a + b)) • p) (-z)
  refine (congrArg (fun t ↦ inner3 t k) ?_).trans this
  simp only [fourMap, LinearMap.coe_mk, AddHom.coe_mk, fourVec, add_vecMulVec, smul_vecMulVec,
    neg_vecMulVec, vecMulVec_neg]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> abel

/-- `ℝ N ⟂ gaugeSpace`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma orth_scal_gauge : Orth3 (scalSpace p q r) (gaugeSpace p q r) := by
  intro h hh k hk
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hh
  obtain ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩, rfl⟩ := hk
  have hx := mem_perp.1 hx; have hy := mem_perp.1 hy; have hz := mem_perp.1 hz
  have hx' : p ⬝ᵥ x = 0 := by rw [dotProduct_comm]; exact hx
  have hy' : q ⬝ᵥ y = 0 := by rw [dotProduct_comm]; exact hy
  have hz' : r ⬝ᵥ z = 0 := by rw [dotProduct_comm]; exact hz
  simp only [gaugeMap, LinearMap.coe_mk, AddHom.coe_mk, inner3_apply, normingMap, normingDiff,
    Prod.smul_mk, frobInner_smul_left, frobInner_add_right, Nuclear.frobInner_vecMulVec, hp, hq,
    hr, hx', hy', hz', mul_zero, zero_mul, add_zero]

/-- `ℝ N ⟂ fourSpace`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma orth_scal_four : Orth3 (scalSpace p q r) (fourSpace p q r) := by
  intro h hh k hk
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hh
  obtain ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩, a, b⟩, rfl⟩ := hk
  have hx := mem_perp.1 hx; have hy := mem_perp.1 hy; have hz := mem_perp.1 hz
  have hx' : p ⬝ᵥ x = 0 := by rw [dotProduct_comm]; exact hx
  have hy' : q ⬝ᵥ y = 0 := by rw [dotProduct_comm]; exact hy
  have hz' : r ⬝ᵥ z = 0 := by rw [dotProduct_comm]; exact hz
  simp only [fourMap, LinearMap.coe_mk, AddHom.coe_mk, inner3_apply, normingMap, fourVec,
    Prod.smul_mk, frobInner_smul_left, frobInner_add_right, frobInner_sub_right,
    frobInner_neg_right, frobInner_smul_right, Nuclear.frobInner_vecMulVec, hp, hq, hr, hx', hy',
    hz', mul_zero, zero_mul, add_zero]
  ring

/-- `gaugeSpace ⟂ fourSpace`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma orth_gauge_four : Orth3 (gaugeSpace p q r) (fourSpace p q r) := by
  rintro _ ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩, rfl⟩ _ ⟨⟨⟨x', hx₂⟩, ⟨y', hy₂⟩, ⟨z', hz₂⟩, a, b⟩, rfl⟩
  have hx := mem_perp.1 hx; have hy := mem_perp.1 hy; have hz := mem_perp.1 hz
  have hx₂ := mem_perp.1 hx₂; have hy₂ := mem_perp.1 hy₂; have hz₂ := mem_perp.1 hz₂
  have hx₂' : p ⬝ᵥ x' = 0 := by rw [dotProduct_comm]; exact hx₂
  have hy₂' : q ⬝ᵥ y' = 0 := by rw [dotProduct_comm]; exact hy₂
  have hz₂' : r ⬝ᵥ z' = 0 := by rw [dotProduct_comm]; exact hz₂
  simp only [gaugeMap, fourMap, LinearMap.coe_mk, AddHom.coe_mk, inner3_apply, normingDiff,
    fourVec, frobInner_add_left, frobInner_add_right, frobInner_sub_right, frobInner_neg_right,
    frobInner_smul_right, Nuclear.frobInner_vecMulVec, hp, hq, hr, hx, hy, hz, hx₂', hy₂', hz₂',
    mul_zero, add_zero, mul_one]
  ring

end Orth

/-! ## Decomposition `M_d(ℝ)³ = ℝN ⊕ gauge ⊕ E₄ ⊕ E₂` -/

section Decomp

variable {p q r : Vec d} (hp : p ⬝ᵥ p = 1) (hq : q ⬝ᵥ q = 1) (hr : r ⬝ᵥ r = 1)
include hp hq hr

/-- Every `h ∈ M_d(ℝ)³` is a sum of vectors of the four spaces. -/
theorem decomp (h : Trip d) :
    ∃ h₁ ∈ scalSpace p q r, ∃ h₂ ∈ gaugeSpace p q r, ∃ h₃ ∈ fourSpace p q r,
      ∃ h₄ ∈ twoSpace p q r, h = h₁ + h₂ + h₃ + h₄ := by
  obtain ⟨A, B, C⟩ := h
  set a := p ⬝ᵥ (A *ᵥ q) with ha
  set b := q ⬝ᵥ (B *ᵥ r) with hb
  set c := p ⬝ᵥ (C *ᵥ r) with hc
  obtain ⟨xA, hxA⟩ : ∃ v, v = A *ᵥ q - a • p := ⟨_, rfl⟩
  obtain ⟨yA, hyA⟩ : ∃ v, v = p ᵥ* A - a • q := ⟨_, rfl⟩
  obtain ⟨xB, hxB⟩ : ∃ v, v = B *ᵥ r - b • q := ⟨_, rfl⟩
  obtain ⟨yB, hyB⟩ : ∃ v, v = q ᵥ* B - b • r := ⟨_, rfl⟩
  obtain ⟨xC, hxC⟩ : ∃ v, v = C *ᵥ r - c • p := ⟨_, rfl⟩
  obtain ⟨yC, hyC⟩ : ∃ v, v = p ᵥ* C - c • r := ⟨_, rfl⟩
  have pxA : xA ⬝ᵥ p = 0 := by
    rw [hxA, sub_dotProduct, smul_dotProduct, hp, dotProduct_comm, ha]; simp
  have pxA' : p ⬝ᵥ xA = 0 := by rw [dotProduct_comm]; exact pxA
  have qyA : yA ⬝ᵥ q = 0 := by
    rw [hyA, sub_dotProduct, smul_dotProduct, hq, ha, dotProduct_mulVec]; simp
  have qxB : xB ⬝ᵥ q = 0 := by
    rw [hxB, sub_dotProduct, smul_dotProduct, hq, dotProduct_comm, hb]; simp
  have qxB' : q ⬝ᵥ xB = 0 := by rw [dotProduct_comm]; exact qxB
  have ryB : yB ⬝ᵥ r = 0 := by
    rw [hyB, sub_dotProduct, smul_dotProduct, hr, hb, dotProduct_mulVec]; simp
  have pxC : xC ⬝ᵥ p = 0 := by
    rw [hxC, sub_dotProduct, smul_dotProduct, hp, dotProduct_comm, hc]; simp
  have pxC' : p ⬝ᵥ xC = 0 := by rw [dotProduct_comm]; exact pxC
  have ryC : yC ⬝ᵥ r = 0 := by
    rw [hyC, sub_dotProduct, smul_dotProduct, hr, hc, dotProduct_mulVec]; simp
  set m := (a + b + c) / 3 with hm
  have hmem : ∀ {u v : Vec d} {w : Vec d}, u ⬝ᵥ w = 0 → v ⬝ᵥ w = 0 →
      ((1 / 2 : ℝ) • (u + v)) ∈ perp w ∧ ((1 / 2 : ℝ) • (u - v)) ∈ perp w := by
    intro u v w hu hv
    simp only [mem_perp, smul_dotProduct, add_dotProduct, sub_dotProduct, hu, hv, add_zero,
      sub_zero, smul_zero, and_self]
  refine ⟨m • normingMap p q r, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
    gaugeMap p q r (⟨_, (hmem pxA pxC).1⟩, ⟨_, (hmem qyA qxB).1⟩, ⟨_, (hmem ryB ryC).1⟩),
    LinearMap.mem_range_self _ _,
    fourMap p q r (⟨_, (hmem pxA pxC).2⟩, ⟨_, (hmem qyA qxB).2⟩, ⟨_, (hmem ryB ryC).2⟩,
      a - m, b - m), LinearMap.mem_range_self _ _, ?_⟩
  have key : m • normingMap p q r
      + gaugeMap p q r (⟨_, (hmem pxA pxC).1⟩, ⟨_, (hmem qyA qxB).1⟩, ⟨_, (hmem ryB ryC).1⟩)
      + fourMap p q r (⟨_, (hmem pxA pxC).2⟩, ⟨_, (hmem qyA qxB).2⟩, ⟨_, (hmem ryB ryC).2⟩,
          a - m, b - m)
      = (vecMulVec xA q + vecMulVec p yA + a • vecMulVec p q,
          vecMulVec xB r + vecMulVec q yB + b • vecMulVec q r,
          vecMulVec xC r + vecMulVec p yC + c • vecMulVec p r) := by
    simp only [gaugeMap, fourMap, LinearMap.coe_mk, AddHom.coe_mk, normingMap, normingDiff,
      fourVec, Prod.smul_mk, Prod.mk_add_mk, add_vecMulVec, vecMulVec_add, smul_vecMulVec,
      vecMulVec_smul, sub_vecMulVec, vecMulVec_sub]
    have hc' : -(a - m + (b - m)) = c - m := by rw [hm]; ring
    rw [hc']
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> module
  refine ⟨((A, B, C) : Trip d) - (vecMulVec xA q + vecMulVec p yA + a • vecMulVec p q,
          vecMulVec xB r + vecMulVec q yB + b • vecMulVec q r,
          vecMulVec xC r + vecMulVec p yC + c • vecMulVec p r), ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [Prod.fst_sub, Prod.snd_sub, vecMul_sub, sub_mulVec, vecMul_add, add_mulVec,
        vecMul_smul, smul_mulVec, vecMul_vecMulVec, vmv_mulVec, hp, hq, hr, pxA', qxB', pxC',
        qyA, ryB, ryC, one_smul, zero_smul, add_zero]
    · rw [hyA]; abel
    · rw [hxA]; abel
    · rw [hyB]; abel
    · rw [hxB]; abel
    · rw [hyC]; abel
    · rw [hxC]; abel
  · rw [key]; abel

end Decomp

/-! ## Dimensions -/

section Dim

variable {p q r : Vec d} (hp : p ⬝ᵥ p = 1) (hq : q ⬝ᵥ q = 1) (hr : r ⬝ᵥ r = 1)
include hp hq hr

/-- `N ≠ 0`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma normingMap_ne_zero : normingMap p q r ≠ 0 := by
  intro h
  have h1 : vecMulVec p q = 0 := congrArg Prod.fst h
  have := Nuclear.frobInner_vecMulVec p q p q
  rw [h1, frobInner_zero_left, hp, hq] at this
  norm_num at this

/-- `dim ℝ N = 1`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma finrank_scalSpace : Module.finrank ℝ (scalSpace p q r) = 1 :=
  finrank_span_singleton (normingMap_ne_zero hp hq hr)

/-- The parametrisation of the gauge directions is injective. (Used in the proof of `prop:Hgen`
("Hessian spectrum").) -/
lemma gaugeMap_injective : Function.Injective (gaugeMap p q r) := by
  refine (injective_iff_map_eq_zero _).2 ?_
  rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩ h0
  have hx := mem_perp.1 hx; have hy := mem_perp.1 hy
  have hx' : p ⬝ᵥ x = 0 := by rw [dotProduct_comm]; exact hx
  simp only [gaugeMap, LinearMap.coe_mk, AddHom.coe_mk, normingDiff] at h0
  have e1 : vecMulVec x q + vecMulVec p y = 0 := congrArg Prod.fst h0
  have e3 : vecMulVec x r + vecMulVec p z = 0 := congrArg (fun t : Trip d ↦ t.2.2) h0
  have ex : x = 0 := by
    have := congrArg (· *ᵥ q) e1
    simpa [add_mulVec, vmv_mulVec, hq, hy] using this
  have ey : y = 0 := by
    have := congrArg (p ᵥ* ·) e1
    simpa [vecMul_add, vecMul_vecMulVec, hp, hx'] using this
  have ez : z = 0 := by
    have := congrArg (p ᵥ* ·) e3
    simpa [vecMul_add, vecMul_vecMulVec, hp, hx'] using this
  subst ex ey ez
  rfl

/-- The parametrisation of `fourSpace` is injective. (Used in the proof of `prop:Hgen` ("Hessian
spectrum").) -/
lemma fourMap_injective : Function.Injective (fourMap p q r) := by
  refine (injective_iff_map_eq_zero _).2 ?_
  rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩, a, b⟩ h0
  have hx := mem_perp.1 hx; have hy := mem_perp.1 hy; have hz := mem_perp.1 hz
  have hx' : p ⬝ᵥ x = 0 := by rw [dotProduct_comm]; exact hx
  have hy' : q ⬝ᵥ y = 0 := by rw [dotProduct_comm]; exact hy
  simp only [fourMap, LinearMap.coe_mk, AddHom.coe_mk, fourVec] at h0
  have e1 : vecMulVec x q + vecMulVec p y + a • vecMulVec p q = 0 := congrArg Prod.fst h0
  have e2 : -vecMulVec y r + vecMulVec q z + b • vecMulVec q r = 0 :=
    congrArg (fun t : Trip d ↦ t.2.1) h0
  have f1 : x + a • p = 0 := by
    have := congrArg (· *ᵥ q) e1
    simpa [add_mulVec, smul_mulVec, vmv_mulVec, hq, hy] using this
  have ha : a = 0 := by
    have := congrArg (· ⬝ᵥ p) f1
    simpa [add_dotProduct, smul_dotProduct, hx, hp] using this
  have ex : x = 0 := by simpa [ha] using f1
  have ey : y = 0 := by
    have := congrArg (p ᵥ* ·) e1
    simpa [vecMul_add, vecMul_smul, vecMul_vecMulVec, hp, hx', ha] using this
  have f2 : z + b • r = 0 := by
    have := congrArg (q ᵥ* ·) e2
    simpa [vecMul_add, vecMul_neg, vecMul_smul, vecMul_vecMulVec, hq, hy'] using this
  have hb : b = 0 := by
    have := congrArg (· ⬝ᵥ r) f2
    simpa [add_dotProduct, smul_dotProduct, mem_perp.1 hz, hr] using this
  have ez : z = 0 := by simpa [hb] using f2
  subst ex ey ez ha hb
  rfl

/-- `dim gaugeSpace = 3(d − 1)`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma finrank_gaugeSpace : Module.finrank ℝ (gaugeSpace p q r) = 3 * (d - 1) := by
  rw [gaugeSpace, LinearMap.finrank_range_of_inj (gaugeMap_injective hp hq hr),
    Module.finrank_prod, Module.finrank_prod, finrank_perp hp, finrank_perp hq, finrank_perp hr]
  ring

/-- `dim fourSpace = 3d − 1`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma finrank_fourSpace : Module.finrank ℝ (fourSpace p q r) = 3 * d - 1 := by
  have h1 := one_le_d_of_unit hp
  rw [fourSpace, LinearMap.finrank_range_of_inj (fourMap_injective hp hq hr)]
  simp only [Module.finrank_prod, finrank_perp hp, finrank_perp hq, finrank_perp hr,
    Module.finrank_self]
  omega

/-- `(ℝ N ⊕ gauge) ⟂ fourSpace`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma orth_scal_gauge_four :
    Orth3 (scalSpace p q r ⊔ gaugeSpace p q r) (fourSpace p q r) :=
  (orth_scal_four hp hq hr).sup_left (orth_gauge_four hp hq hr)

/-- `(ℝ N ⊕ gauge ⊕ fourSpace) ⟂ twoSpace`.
(Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma orth_sgf_two :
    Orth3 (scalSpace p q r ⊔ gaugeSpace p q r ⊔ fourSpace p q r) (twoSpace p q r) :=
  ((orth_scal_two hp hq hr).sup_left (orth_gauge_two hp hq hr)).sup_left (orth_four_two hp hq hr)

/-- The four spaces span `M_d(ℝ)³`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma sup_four_eq_top :
    scalSpace p q r ⊔ gaugeSpace p q r ⊔ fourSpace p q r ⊔ twoSpace p q r = ⊤ := by
  refine eq_top_iff.2 fun h _ ↦ ?_
  obtain ⟨h₁, h₁m, h₂, h₂m, h₃, h₃m, h₄, h₄m, rfl⟩ := decomp hp hq hr h
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left h₁m)))
    (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right h₂m))))
    (Submodule.mem_sup_left (Submodule.mem_sup_right h₃m))) (Submodule.mem_sup_right h₄m)

/-- `dim twoSpace = 3(d − 1)²`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma finrank_twoSpace : Module.finrank ℝ (twoSpace p q r) = 3 * (d - 1) ^ 2 := by
  have htop := congrArg (fun U : Submodule ℝ (Trip d) ↦ Module.finrank ℝ U)
    (sup_four_eq_top hp hq hr)
  simp only [finrank_top, finrank_trip] at htop
  rw [(orth_sgf_two hp hq hr).finrank_sup, (orth_scal_gauge_four hp hq hr).finrank_sup,
    (orth_scal_gauge hp hq hr).finrank_sup, finrank_scalSpace hp hq hr,
    finrank_gaugeSpace hp hq hr, finrank_fourSpace hp hq hr] at htop
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := one_le_d_of_unit hp; omega⟩
  simp only [Nat.add_sub_cancel] at htop ⊢
  have : 3 * (n + 1) - 1 = 3 * n + 2 := by omega
  rw [this] at htop
  nlinarith

end Dim

/-! ## Eigenspaces from an orthogonal eigen-decomposition -/

/-- Additivity of `inner3` over finite sums. (Used in the proof of `prop:Hgen` ("Hessian
spectrum").) -/
lemma inner3_sum_left {ι : Type*} (s : Finset ι) (f : ι → Trip d) (k : Trip d) :
    inner3 (∑ j ∈ s, f j) k = ∑ j ∈ s, inner3 (f j) k := by
  rw [map_sum, LinearMap.sum_apply]

/-- If `T` acts by the distinct scalars `ev j` on mutually orthogonal subspaces `W j` that span,
then `eigenspace T (ev j) = W j` and `T` has no other eigenvalue. -/
theorem eigenspace_of_orthDecomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Module.End ℝ (Trip d)) (W : ι → Submodule ℝ (Trip d)) (ev : ι → ℝ)
    (hev : Function.Injective ev) (hT : ∀ j, ∀ h ∈ W j, T h = ev j • h)
    (horth : ∀ i j, i ≠ j → Orth3 (W i) (W j))
    (hspan : ∀ h, ∃ g : ι → Trip d, (∀ j, g j ∈ W j) ∧ h = ∑ j, g j) :
    (∀ j, T.eigenspace (ev j) = W j) ∧ (∀ μ, (∀ j, ev j ≠ μ) → T.eigenspace μ = ⊥) := by
  -- the key step: the components of an eigenvector outside its eigenvalue vanish
  have key : ∀ μ h, T h = μ • h → ∀ g : ι → Trip d, (∀ j, g j ∈ W j) → h = ∑ j, g j →
      ∀ k, ev k ≠ μ → g k = 0 := by
    intro μ h hTh g hg hsum k hk
    have e1 : inner3 (T h) (g k) = ev k * inner3 (g k) (g k) := by
      rw [hsum, map_sum, inner3_sum_left, Finset.sum_eq_single k]
      · rw [hT k _ (hg k), map_smul, LinearMap.smul_apply, smul_eq_mul]
      · intro j _ hj
        rw [hT j _ (hg j), map_smul, LinearMap.smul_apply, horth j k hj _ (hg j) _ (hg k),
          smul_zero]
      · simp
    have e2 : inner3 (T h) (g k) = μ * inner3 (g k) (g k) := by
      rw [hTh, map_smul, LinearMap.smul_apply, smul_eq_mul, hsum, inner3_sum_left,
        Finset.sum_eq_single k]
      · intro j _ hj; exact horth j k hj _ (hg j) _ (hg k)
      · simp
    have : (ev k - μ) * inner3 (g k) (g k) = 0 := by rw [sub_mul, ← e1, ← e2, sub_self]
    exact inner3_self_eq_zero ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hk))
  refine ⟨fun j ↦ le_antisymm (fun h hh ↦ ?_) (fun h hh ↦ ?_), fun μ hμ ↦ ?_⟩
  · obtain ⟨g, hg, hsum⟩ := hspan h
    have hz := key _ h (Module.End.mem_eigenspace_iff.1 hh) g hg hsum
    rw [hsum, Finset.sum_eq_single j (fun i _ hi ↦ hz i (fun e ↦ hi (hev e))) (by simp)]
    exact hg j
  · exact Module.End.mem_eigenspace_iff.2 (hT j h hh)
  · refine (Submodule.eq_bot_iff _).2 fun h hh ↦ ?_
    obtain ⟨g, hg, hsum⟩ := hspan h
    have hz := key _ h (Module.End.mem_eigenspace_iff.1 hh) g hg hsum
    rw [hsum]
    exact Finset.sum_eq_zero fun j _ ↦ hz j (hμ j)

/-! ## `prop:Hgen`, matrix level -/

section Spectrum

variable {p q r : Vec d} (hp : p ⬝ᵥ p = 1) (hq : q ⬝ᵥ q = 1) (hr : r ⬝ᵥ r = 1)
include hp hq hr

/-- The four spaces, indexed by `Fin 4`, with eigenvalues `−2, 0, 4, 2`. -/
private def specSpace (p q r : Vec d) : Fin 4 → Submodule ℝ (Trip d) :=
  ![scalSpace p q r, gaugeSpace p q r, fourSpace p q r, twoSpace p q r]

/-- The four eigenvalues `−2, 0, 4, 2`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
private def specVal : Fin 4 → ℝ := ![-2, 0, 4, 2]

omit hp hq hr in
/-- The four eigenvalues are distinct. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
private lemma specVal_injective : Function.Injective specVal := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [specVal] at h ⊢ <;> norm_num at h

/-- The four spaces are mutually orthogonal. (Used in the proof of `prop:Hgen` ("Hessian
spectrum").) -/
private lemma spec_orth : ∀ i j, i ≠ j → Orth3 (specSpace p q r i) (specSpace p q r j) := by
  have o1 := orth_scal_gauge hp hq hr
  have o2 := orth_scal_four hp hq hr
  have o3 := orth_scal_two hp hq hr
  have o4 := orth_gauge_four hp hq hr
  have o5 := orth_gauge_two hp hq hr
  have o6 := orth_four_two hp hq hr
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [specSpace] at hij ⊢ <;>
    first | assumption | exact Orth3.symm ‹_›

/-- `hessOp N` acts on the four spaces by `−2, 0, 4, 2`. (Used in the proof of `prop:Hgen` ("Hessian
spectrum").) -/
private lemma spec_eigen : ∀ j, ∀ h ∈ specSpace p q r j,
    hessOp (normingMap p q r) h = specVal j • h := by
  intro j h hh
  fin_cases j
  · exact hessOp_scal hp hq hr hh
  · exact hessOp_gauge hp hq hr hh
  · exact hessOp_four hp hq hr hh
  · exact hessOp_two hh

/-- The four spaces span. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
private lemma spec_span : ∀ h, ∃ g : Fin 4 → Trip d, (∀ j, g j ∈ specSpace p q r j) ∧
    h = ∑ j, g j := by
  intro h
  obtain ⟨h₁, h₁m, h₂, h₂m, h₃, h₃m, h₄, h₄m, rfl⟩ := decomp hp hq hr h
  refine ⟨![h₁, h₂, h₃, h₄], fun j ↦ ?_, ?_⟩
  · fin_cases j <;> simpa [specSpace]
  · simp [Fin.sum_univ_four, add_assoc]

/-- **`prop:Hgen`** ("Hessian spectrum"), per-neuron block, matrix level. Let `p, q, r` be unit
vectors and `N = (p qᵀ, q rᵀ, p rᵀ)`. The per-neuron Hessian block `hessOp N = 2I − 2·adjOp N`
(`adjOp N` = Hessian of `tr(XYZᵀ)` at `N`), a self-adjoint operator on `M_d(ℝ)³` with the
Frobenius inner product (`inner3_hessOp_symm`), has exactly the eigenvalues `−2, 0, 4, 2`:
* `eigenspace (−2) = ℝ N` (the neuron's scaling), of dimension `1`;
* `eigenspace 0 = gaugeSpace` (the gauge directions), of dimension `3(d−1)`;
* `eigenspace 4 = fourSpace`, of dimension `3d − 1`;
* `eigenspace 2 = twoSpace`, of dimension `3(d−1)²`;
* `eigenspace μ = ⊥` for every other `μ`.
(The four dimensions add up to `3d² = dim M_d(ℝ)³`, `finrank_trip`.) -/
theorem hessOp_spectrum :
    (hessOp (normingMap p q r)).eigenspace (-2) = scalSpace p q r ∧
    (hessOp (normingMap p q r)).eigenspace 0 = gaugeSpace p q r ∧
    (hessOp (normingMap p q r)).eigenspace 4 = fourSpace p q r ∧
    (hessOp (normingMap p q r)).eigenspace 2 = twoSpace p q r ∧
    (∀ μ : ℝ, μ ≠ -2 → μ ≠ 0 → μ ≠ 4 → μ ≠ 2 → (hessOp (normingMap p q r)).eigenspace μ = ⊥) ∧
    Module.finrank ℝ (scalSpace p q r) = 1 ∧
    Module.finrank ℝ (gaugeSpace p q r) = 3 * (d - 1) ∧
    Module.finrank ℝ (fourSpace p q r) = 3 * d - 1 ∧
    Module.finrank ℝ (twoSpace p q r) = 3 * (d - 1) ^ 2 := by
  obtain ⟨h1, h2⟩ := eigenspace_of_orthDecomp (hessOp (normingMap p q r)) (specSpace p q r)
    specVal specVal_injective (spec_eigen hp hq hr) (spec_orth hp hq hr) (spec_span hp hq hr)
  refine ⟨h1 0, h1 1, h1 2, h1 3, fun μ m1 m2 m3 m4 ↦ h2 μ fun j ↦ ?_,
    finrank_scalSpace hp hq hr, finrank_gaugeSpace hp hq hr, finrank_fourSpace hp hq hr,
    finrank_twoSpace hp hq hr⟩
  fin_cases j <;> simp [specVal] <;> [exact m1.symm; exact m2.symm; exact m3.symm; exact m4.symm]

/-- **`prop:Hgen`** ("Hessian spectrum"): the `−2`-eigenvector is the neuron itself,
`hessOp N N = −2 N`. -/
theorem hessOp_normingMap : hessOp (normingMap p q r) (normingMap p q r)
    = (-2 : ℝ) • normingMap p q r :=
  hessOp_scal hp hq hr (Submodule.mem_span_singleton_self _)

/-- **`prop:Hgen`** ("Hessian spectrum"), the block bound behind "`H ≥ 2` off the danger space":
if `h ⊥ ℝN ⊕ gauge` then `⟪hessOp N h, h⟫ ≥ 2 ⟪h, h⟫`. -/
theorem hessOp_ge_two {h : Trip d} (hh : Orth3 (ℝ ∙ h) (scalSpace p q r ⊔ gaugeSpace p q r)) :
    2 * inner3 h h ≤ inner3 (hessOp (normingMap p q r) h) h := by
  obtain ⟨h₁, h₁m, h₂, h₂m, h₃, h₃m, h₄, h₄m, rfl⟩ := decomp hp hq hr h
  have o12 := orth_scal_gauge hp hq hr h₁ h₁m h₂ h₂m
  have o13 := orth_scal_four hp hq hr h₁ h₁m h₃ h₃m
  have o14 := orth_scal_two hp hq hr h₁ h₁m h₄ h₄m
  have o23 := orth_gauge_four hp hq hr h₂ h₂m h₃ h₃m
  have o24 := orth_gauge_two hp hq hr h₂ h₂m h₄ h₄m
  have o34 := orth_four_two hp hq hr h₃ h₃m h₄ h₄m
  have e1 := hh _ (Submodule.mem_span_singleton_self _) h₁ (Submodule.mem_sup_left h₁m)
  have e2 := hh _ (Submodule.mem_span_singleton_self _) h₂ (Submodule.mem_sup_right h₂m)
  simp only [map_add, LinearMap.add_apply, o12, o13, o14, o23, o24, inner3_comm h₂ h₁,
    inner3_comm h₃ h₁, inner3_comm h₄ h₁, inner3_comm h₃ h₂, inner3_comm h₄ h₂,
    add_zero, zero_add] at e1 e2
  have z1 : h₁ = 0 := inner3_self_eq_zero e1
  have z2 : h₂ = 0 := inner3_self_eq_zero e2
  subst z1 z2
  simp only [zero_add, map_add, hessOp_four hp hq hr h₃m, hessOp_two h₄m, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, o34, inner3_comm h₄ h₃]
  nlinarith [inner3_self_nonneg h₃, inner3_self_nonneg h₄]

/-- **`prop:Hgen`** ("Hessian spectrum"): off the scaling direction the block is positive
semidefinite: if `h ⊥ N` then `⟪hessOp N h, h⟫ ≥ 0`. -/
theorem hessOp_nonneg {h : Trip d} (hh : inner3 h (normingMap p q r) = 0) :
    0 ≤ inner3 (hessOp (normingMap p q r) h) h := by
  obtain ⟨h₁, h₁m, h₂, h₂m, h₃, h₃m, h₄, h₄m, rfl⟩ := decomp hp hq hr h
  have o12 := orth_scal_gauge hp hq hr h₁ h₁m h₂ h₂m
  have o13 := orth_scal_four hp hq hr h₁ h₁m h₃ h₃m
  have o14 := orth_scal_two hp hq hr h₁ h₁m h₄ h₄m
  have o23 := orth_gauge_four hp hq hr h₂ h₂m h₃ h₃m
  have o24 := orth_gauge_two hp hq hr h₂ h₂m h₄ h₄m
  have o34 := orth_four_two hp hq hr h₃ h₃m h₄ h₄m
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h₁m
  have hN : inner3 (c • normingMap p q r) (c • normingMap p q r) = 0 := by
    have := congrArg (c * ·) hh
    simp only [map_add, LinearMap.add_apply, mul_zero] at this
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at this o12 o13 o14 ⊢
    rw [inner3_comm h₂, inner3_comm h₃, inner3_comm h₄] at this
    nlinarith
  have z1 : c • normingMap p q r = 0 := inner3_self_eq_zero hN
  rw [z1] at o12 o13 o14 ⊢
  simp only [zero_add, map_add, hessOp_gauge hp hq hr h₂m, hessOp_four hp hq hr h₃m,
    hessOp_two h₄m, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, o23, o24,
    o34, inner3_comm h₃ h₂, inner3_comm h₄ h₂, inner3_comm h₄ h₃, zero_smul]
  nlinarith [inner3_self_nonneg h₃, inner3_self_nonneg h₄]

end Spectrum

/-! ## Gauge directions and the danger space (link to `General/Nuclear.lean`) -/

section Gauge

variable {p q r : Vec d}

/-- **`prop:Hgen`** ("Hessian spectrum") / **`prop:nuclear`** ("Nuclear decompositions"): the
`0`-eigenspace `gaugeSpace` is the tangent space `Nuclear.normingTangent p q r` of the norming set
at `(p qᵀ, q rᵀ, p rᵀ)`. -/
theorem coe_gaugeSpace : (gaugeSpace p q r : Set (Trip d)) = normingTangent p q r := by
  ext T
  constructor
  · rintro ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩, rfl⟩
    exact ⟨x, y, z, mem_perp.1 hx, mem_perp.1 hy, mem_perp.1 hz, rfl⟩
  · rintro ⟨x, y, z, hx, hy, hz, rfl⟩
    exact ⟨(⟨x, mem_perp.2 hx⟩, ⟨y, mem_perp.2 hy⟩, ⟨z, mem_perp.2 hz⟩), rfl⟩

/-- **`prop:Hgen`** ("Hessian spectrum"): "the `0`-eigenvectors are the infinitesimal rotations of
`p, q, r`": at a neuron `κ N` (`κ ≠ 0`), the gauge directions `Nuclear.gaugeAt (κ N)` (tangent
vectors of the `O(d)³` action of `thm:config`(6)) are exactly `gaugeSpace p q r`. -/
theorem gaugeAt_eq_gaugeSpace {κ : ℝ} (hκ : κ ≠ 0) (hp : p ⬝ᵥ p = 1) (hq : q ⬝ᵥ q = 1)
    (hr : r ⬝ᵥ r = 1) : gaugeAt (κ • normingMap p q r) = (gaugeSpace p q r : Set (Trip d)) := by
  rw [coe_gaugeSpace]
  ext D
  constructor
  · rintro ⟨Ω₁, Ω₂, Ω₃, h₁, h₂, h₃, rfl⟩
    rw [Nuclear.gauge_action_eq h₂ h₃, Nuclear.smul_normingDiff]
    refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;>
      simp only [smul_dotProduct, Nuclear.IsSkew.dot_mulVec_self, h₁, h₂, h₃, smul_zero]
  · rintro ⟨a, b, e, ha, hb, he, rfl⟩
    obtain ⟨Ω₁, h₁, e₁⟩ := Nuclear.exists_skew_mulVec hp (v := κ⁻¹ • a)
      (by rw [smul_dotProduct, ha, smul_zero])
    obtain ⟨Ω₃, h₃, e₃⟩ := Nuclear.exists_skew_mulVec hq (v := κ⁻¹ • b)
      (by rw [smul_dotProduct, hb, smul_zero])
    obtain ⟨Ω₂, h₂, e₂⟩ := Nuclear.exists_skew_mulVec hr (v := κ⁻¹ • e)
      (by rw [smul_dotProduct, he, smul_zero])
    refine ⟨Ω₁, Ω₂, Ω₃, h₁, h₂, h₃, ?_⟩
    rw [Nuclear.gauge_action_eq h₂ h₃, e₁, e₂, e₃, Nuclear.smul_normingDiff, smul_smul, smul_smul,
      smul_smul, mul_inv_cancel₀ hκ, one_smul, one_smul, one_smul]

/-- **`prop:Hgen`** ("Hessian spectrum") / **`prop:nuclear`** ("Nuclear decompositions"): the
per-neuron danger space `ℝθ_i ⊕ gauge_i` at a neuron `κ N` (`κ ≠ 0`), `Nuclear.dangerAt (κ N)`, is
the sum `ℝ N ⊕ gaugeSpace` of the `−2`- and `0`-eigenspaces of `hessOp N`. -/
theorem dangerAt_eq_sup {κ : ℝ} (hκ : κ ≠ 0) (hp : p ⬝ᵥ p = 1) (hq : q ⬝ᵥ q = 1)
    (hr : r ⬝ᵥ r = 1) :
    dangerAt (κ • normingMap p q r) = ((scalSpace p q r ⊔ gaugeSpace p q r : Submodule ℝ _) :
      Set (Trip d)) := by
  rw [Nuclear.dangerAt_eq hκ hp hq hr]
  ext D
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_sup, scalSpace,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨s, T, hT, rfl⟩
    refine ⟨_, ⟨s, rfl⟩, T, ?_, rfl⟩
    rw [← SetLike.mem_coe, coe_gaugeSpace]; exact hT
  · rintro ⟨_, ⟨s, rfl⟩, T, hT, rfl⟩
    refine ⟨s, T, ?_, rfl⟩
    rw [← coe_gaugeSpace]; exact hT

/-- **`prop:Hgen`** ("Hessian spectrum"): the per-neuron danger space has dimension `3d − 2`. -/
theorem finrank_dangerSpace (hp : p ⬝ᵥ p = 1) (hq : q ⬝ᵥ q = 1) (hr : r ⬝ᵥ r = 1) :
    Module.finrank ℝ (scalSpace p q r ⊔ gaugeSpace p q r : Submodule ℝ (Trip d)) = 3 * d - 2 := by
  rw [(orth_scal_gauge hp hq hr).finrank_sup, finrank_scalSpace hp hq hr,
    finrank_gaugeSpace hp hq hr]
  have := one_le_d_of_unit hp
  omega

end Gauge

end General

end O56

end MAIS05
