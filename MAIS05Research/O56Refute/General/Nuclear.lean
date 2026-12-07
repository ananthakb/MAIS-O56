module

public import MAIS05Research.O56Refute.Family

/-!
# Nuclear decompositions of matrix multiplication (paper Prop. `prop:nuclear`)

Paper `paper/o56.tex`, §9.3 ("Nuclear decompositions") and the proof in Appendix F.

Identify `M_d(ℝ)^{⊗3}` with trilinear forms on `M_d(ℝ)` via the Frobenius product (`Tri d`); the
rank-one tensor `x ⊗ y ⊗ z` is `(X, Y, Z) ↦ ⟨x,X⟩_F ⟨y,Y⟩_F ⟨z,Z⟩_F` (`rankOne`), and the
matrix-multiplication tensor is `𝖬_d(X, Y, Z) = tr(X Y Zᵀ)` (`matMul`). Mathlib has no tensor
nuclear norm, so `nuclearNorm T` is defined as the infimum of the total weights `Σ_l |w_l|` of
finite decompositions `T = Σ_l w_l x_l ⊗ y_l ⊗ z_l` into unit (Frobenius-norm) rank-one tensors.

**Prop. `prop:nuclear`.** For a balanced rank-one frame `{p_j r_jᵀ}` of size `ℓ` and orthonormal
bases `q_{j,1..d}`:
1. `Σ_j Σ_s (p_j q_{j,s}ᵀ) ⊗ (q_{j,s} r_jᵀ) ⊗ (p_j r_jᵀ) = (ℓ/d²) 𝖬_d` — `frame_identity`;
2. this writes `𝖬_d` as a sum of `ℓd` unit rank-one tensors with weights `d²/ℓ`, of total weight
   `d³ = ‖𝖬_d‖_*`, a nuclear decomposition — `frame_isNuclearDecomp`, `nuclearNorm_matMul`;
3. the per-neuron Lagrangian `2μ₀c_χΛ_χ` is a multiple of `⟨𝖬_d, ·⟩`, the dual certificate —
   `lagrangian_eq_smul_matMul`, `isDualCertificate_matMul`;
4. the danger space of Prop. `prop:Hgen` is the tangent space of the norming set
   `{(xyᵀ, yzᵀ, xzᵀ)}` together with the scaling — `matMul_eq_one_iff` (the norming set),
   `dangerAt_eq` (per neuron).

The bundled statements are `prop_nuclear` (items 1, 2, 4 and the dual certificate) and
`prop_nuclear_lagrangian` (item 3).

**Cited inputs.** The value `‖𝖬_d‖_* = d³`, for which the paper cites Derksen [Thm. 1.9, Cor. 1.10],
is proved here directly (dual certificate `⟨𝖬_d,·⟩` plus the conventional decomposition), so no
hypothesis stands for it. Item 3 uses eq. `eq:Tmatrix`, which rests on the recalled fact (R2)
(Schur orthogonality of matrix coefficients, Serre); (R2) is the explicit hypothesis
`SchurOrthogonality`, and it is verified for the standard representation of `S₃`
(`schurOrthogonality_rho`).

**Local minimal objects** (to be unified with the frames / configurations formalization):
`IsBalancedRankOneFrame` (Def. `def:brf`), `IsOrthonormalFamily` (the bases `q_{j,s}` of
Def. `def:config`), `gaugeAt`, `dangerAt` (Prop. `prop:Hgen`, per neuron, matrix coordinates),
`charLambda`, `coordFun` (§4.3, §9.2).
-/

@[expose] public noncomputable section

open Finset Matrix

namespace MAIS05

namespace O56

namespace Nuclear

variable {d : ℕ}

/-- `M_d(ℝ)`, the real `d × d` matrices (§9 and Appendix F of the paper). -/
abbrev Mat (d : ℕ) : Type := Matrix (Fin d) (Fin d) ℝ
/-- Trilinear forms on `M_d(ℝ)`. The paper (§9.3, before Prop. `prop:nuclear`) identifies
`M_d(ℝ)^{⊗3}` with trilinear forms via the Frobenius product; we work with trilinear forms
throughout. -/
abbrev Tri (d : ℕ) := Mat d →ₗ[ℝ] Mat d →ₗ[ℝ] Mat d →ₗ[ℝ] ℝ

/-- The Frobenius inner product `⟨X, Y⟩_F = tr(XᵀY) = Σ_{ij} X_{ij} Y_{ij}` (paper §4.2). -/
def frobInner (X Y : Mat d) : ℝ := ∑ i, ∑ j, X i j * Y i j

/-- The Frobenius inner product as a bilinear map. -/
def frobB (d : ℕ) : Mat d →ₗ[ℝ] Mat d →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ frobInner
    (fun X X' Y => by simp [frobInner, add_mul, Finset.sum_add_distrib])
    (fun c X Y => by simp [frobInner, Finset.mul_sum, mul_assoc])
    (fun X Y Y' => by simp [frobInner, mul_add, Finset.sum_add_distrib])
    (fun c X Y => by simp [frobInner, Finset.mul_sum, mul_left_comm])

/-- Unfolding lemma for `frobB` (used in the proof of Prop. `prop:nuclear`). -/
@[simp] lemma frobB_apply (X Y : Mat d) : frobB d X Y = frobInner X Y := rfl

/-- Symmetry of the Frobenius product (used in the proof of Prop. `prop:nuclear`). -/
lemma frobInner_comm (X Y : Mat d) : frobInner X Y = frobInner Y X := by
  simp [frobInner, mul_comm]

/-- The matrix unit `E_{ij}`; the `E_{ij}` form an orthonormal basis of `M_d(ℝ)`. -/
abbrev Eij (i j : Fin d) : Mat d := Matrix.single i j 1

/-- `⟨X, E_{ij}⟩_F = X_{ij}` (used in the proof of Prop. `prop:nuclear`). -/
@[simp] lemma frobInner_single (X : Mat d) (i j : Fin d) : frobInner X (Eij i j) = X i j := by
  simp [frobInner, Matrix.single_apply, ite_and]

/-- `⟨E_{ij}, X⟩_F = X_{ij}` (used in the proof of Prop. `prop:nuclear`). -/
@[simp] lemma single_frobInner (X : Mat d) (i j : Fin d) : frobInner (Eij i j) X = X i j := by
  rw [frobInner_comm]; exact frobInner_single X i j

/-- Expansion `X = Σ_{ij} X_{ij} E_{ij}` (used in the proof of Prop. `prop:nuclear`). -/
lemma mat_eq_sum (X : Mat d) : X = ∑ i, ∑ j, X i j • Eij i j := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  simp [Matrix.smul_single]

/-- The rank-one tensor `x ⊗ y ⊗ z` (`x, y, z ∈ M_d(ℝ)`), as the trilinear form `(X, Y, Z) ↦ ⟨x,
X⟩_F ⟨y, Y⟩_F ⟨z, Z⟩_F` (the identification of the paper, §9.3). -/
def rankOne (x y z : Mat d) : Tri d :=
  (frobB d x).smulRight ((frobB d y).smulRight (frobB d z))

/-- Evaluation of `x ⊗ y ⊗ z` (used in the proof of Prop. `prop:nuclear`). -/
@[simp] lemma rankOne_apply (x y z X Y Z : Mat d) :
    rankOne x y z X Y Z = frobInner x X * frobInner y Y * frobInner z Z := by
  simp [rankOne, mul_assoc]

/-- The matrix-multiplication tensor `𝖬_d`, `𝖬_d(X, Y, Z) = tr(X Y Zᵀ)` (paper §9.3), built as `(X,
Y, Z) ↦ ⟨XY, Z⟩_F`; see `matMul_apply` for the trace form. -/
def matMul (d : ℕ) : Tri d := (LinearMap.mul ℝ (Mat d)).compr₂ (frobB d)

/-- `𝖬_d(X,Y,Z) = ⟨XY, Z⟩_F` (used in the proof of Prop. `prop:nuclear`). -/
lemma matMul_eq_frobInner (X Y Z : Mat d) : matMul d X Y Z = frobInner (X * Y) Z := rfl

/-- `𝖬_d(X,Y,Z) = tr(X Y Zᵀ)`: `matMul` is the tensor of the paper (§9.3). -/
lemma matMul_apply (X Y Z : Mat d) : matMul d X Y Z = Matrix.trace (X * Y * Zᵀ) := by
  simp [matMul, frobInner, Matrix.trace, Matrix.mul_apply]

/-- Coordinates: `𝖬_d(X,Y,Z) = Σ_{ijk} X_{ij} Y_{jk} Z_{ik}` (used in the proof of Prop.
`prop:nuclear`). -/
lemma matMul_apply_sum (X Y Z : Mat d) :
    matMul d X Y Z = ∑ i, ∑ j, ∑ k, X i j * Y j k * Z i k := by
  simp only [matMul_eq_frobInner, frobInner, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

/-- The conventional decomposition `𝖬_d = Σ_{ijk} E_{ij} ⊗ E_{jk} ⊗ E_{ik}` (`d³` unit rank-one
tensors of weight `1`). Used for the value `‖𝖬_d‖_* = d³` in Prop. `prop:nuclear` (Nuclear
decompositions). -/
lemma matMul_eq_sum_rankOne :
    matMul d = ∑ i, ∑ j, ∑ k, rankOne (Eij i j) (Eij j k) (Eij i k) := by
  ext X Y Z
  simp [matMul_apply_sum, LinearMap.sum_apply]

/-- `𝖬_d(E_{ij}, E_{jk}, E_{ik}) = 1` (used in the proof of Prop. `prop:nuclear`). -/
lemma matMul_single (i j k : Fin d) : matMul d (Eij i j) (Eij j k) (Eij i k) = 1 := by
  rw [matMul_apply_sum]
  simp [Matrix.single_apply, ite_and]

/-- The matrix unit `E_a`, indexed by a pair `a = (i, j)`. -/
abbrev Epair (a : Fin d × Fin d) : Mat d := Eij a.1 a.2

/-- Expansion `X = Σ_a X_a E_a` over pairs (used in the proof of Prop. `prop:nuclear`). -/
lemma mat_eq_sum' (X : Mat d) : X = ∑ a : Fin d × Fin d, X a.1 a.2 • Epair a := by
  rw [Fintype.sum_prod_type]; exact mat_eq_sum X

/-- The Frobenius (Hilbert–Schmidt) inner product `⟨S, T⟩` on `M_d(ℝ)^{⊗3}`, computed in the
orthonormal basis `E_a ⊗ E_b ⊗ E_c`; linear in `T`. The paper's pairing `⟨𝖬_d, ·⟩` in Prop.
`prop:nuclear` (Nuclear decompositions) is `tpair (matMul d)`. -/
def tpair (S : Tri d) : Tri d →ₗ[ℝ] ℝ where
  toFun T := ∑ a, ∑ b, ∑ c, S (Epair a) (Epair b) (Epair c) * T (Epair a) (Epair b) (Epair c)
  map_add' T T' := by
    simp only [LinearMap.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c T := by
    simp only [LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_left_comm]

/-- Unfolding lemma for `tpair` (used in the proof of Prop. `prop:nuclear`). -/
lemma tpair_apply (S T : Tri d) :
    tpair S T = ∑ a, ∑ b, ∑ c,
      S (Epair a) (Epair b) (Epair c) * T (Epair a) (Epair b) (Epair c) := rfl

/-- Symmetry of the tensor inner product (used in the proof of Prop. `prop:nuclear`). -/
lemma tpair_comm (S T : Tri d) : tpair S T = tpair T S := by
  simp only [tpair_apply, mul_comm]

/-- `⟨S, x ⊗ y ⊗ z⟩ = S(x, y, z)`: the pairing with a rank-one tensor is evaluation of the trilinear
form (used in the proof of Prop. `prop:nuclear`). -/
lemma tpair_rankOne (S : Tri d) (x y z : Mat d) : tpair S (rankOne x y z) = S x y z := by
  conv_rhs => rw [mat_eq_sum' x, mat_eq_sum' y, mat_eq_sum' z]
  simp only [tpair_apply, rankOne_apply, frobInner_single, map_sum,
    map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, c]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl
    fun _ _ => by ring

/-- `⟨𝖬_d, T⟩ = Σ_{ijk} T(E_{ij}, E_{jk}, E_{ik})` (used in the proof of Prop. `prop:nuclear`). -/
lemma tpair_matMul (T : Tri d) :
    tpair (matMul d) T = ∑ i, ∑ j, ∑ k, T (Eij i j) (Eij j k) (Eij i k) := by
  rw [tpair_comm, matMul_eq_sum_rankOne]
  simp [map_sum, tpair_rankOne]

/-- `⟨𝖬_d, 𝖬_d⟩ = d³` (used in the proof of Prop. `prop:nuclear` (Nuclear decompositions): the value
of the dual certificate). -/
lemma tpair_matMul_self : tpair (matMul d) (matMul d) = (d : ℝ) ^ 3 := by
  rw [tpair_matMul]
  simp [matMul_single]
  ring


/-- The Frobenius product as a single sum over pairs (used in the proof of Prop. `prop:nuclear`). -/
lemma frobInner_eq_sum_pair (X Y : Mat d) :
    frobInner X Y = ∑ a : Fin d × Fin d, X a.1 a.2 * Y a.1 a.2 := by
  rw [Fintype.sum_prod_type]; rfl

/-- `‖X‖_F² ≥ 0` (used in the proof of Prop. `prop:nuclear`). -/
lemma frobInner_self_nonneg (X : Mat d) : 0 ≤ frobInner X X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- Cauchy–Schwarz for the Frobenius product (used in the proof of Prop. `prop:nuclear`). -/
lemma sq_frobInner_le (X Y : Mat d) : frobInner X Y ^ 2 ≤ frobInner X X * frobInner Y Y := by
  simp only [frobInner_eq_sum_pair, ← pow_two]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- Submultiplicativity `‖XY‖_F ≤ ‖X‖_F ‖Y‖_F`, squared (used in the proof of Prop. `prop:nuclear`).
-/
lemma frobInner_mul_self_le (X Y : Mat d) :
    frobInner (X * Y) (X * Y) ≤ frobInner X X * frobInner Y Y := by
  have h : ∀ i k, (X * Y) i k * (X * Y) i k ≤ (∑ j, X i j * X i j) * (∑ j, Y j k * Y j k) := by
    intro i k
    simp only [Matrix.mul_apply, ← pow_two]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  calc frobInner (X * Y) (X * Y) ≤ ∑ i, ∑ k, (∑ j, X i j * X i j) * (∑ j, Y j k * Y j k) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => h i k
    _ = (∑ i, ∑ j, X i j * X i j) * (∑ k, ∑ j, Y j k * Y j k) := by rw [Finset.sum_mul_sum]
    _ = frobInner X X * frobInner Y Y := by
        rw [Finset.sum_comm (f := fun k j => Y j k * Y j k)]; rfl

/-- `tr(XYZᵀ)² ≤ ‖X‖_F² ‖Y‖_F² ‖Z‖_F²` (proof of Prop. `prop:nuclear` (Nuclear decompositions); the
paper uses the sharper `tr(XYZᵀ) ≤ ‖X‖_op ‖Y‖_F ‖Z‖_F`, but only the Frobenius bound is needed). -/
lemma sq_matMul_le (X Y Z : Mat d) :
    matMul d X Y Z ^ 2 ≤ frobInner X X * frobInner Y Y * frobInner Z Z := by
  rw [matMul_eq_frobInner]
  calc frobInner (X * Y) Z ^ 2 ≤ frobInner (X * Y) (X * Y) * frobInner Z Z := sq_frobInner_le _ _
    _ ≤ frobInner X X * frobInner Y Y * frobInner Z Z :=
        mul_le_mul_of_nonneg_right (frobInner_mul_self_le X Y) (frobInner_self_nonneg Z)

/-- `X` is a unit vector of `M_d(ℝ)` for the Frobenius norm: `‖X‖_F = 1`. -/
def IsUnitF (X : Mat d) : Prop := frobInner X X = 1

/-- The spectral norm of `𝖬_d` is at most `1`: `|tr(XYZᵀ)| ≤ 1` for unit `X, Y, Z` (used in the
proof of Prop. `prop:nuclear`). -/
lemma abs_matMul_le_one {X Y Z : Mat d} (hX : IsUnitF X) (hY : IsUnitF Y) (hZ : IsUnitF Z) :
    |matMul d X Y Z| ≤ 1 := by
  have h := sq_matMul_le X Y Z
  rw [hX, hY, hZ] at h
  exact (sq_le_one_iff_abs_le_one _).mp (by simpa using h)

/-- `T = Σ_l w_l x_l ⊗ y_l ⊗ z_l` is a decomposition of `T` into unit rank-one tensors (each factor
of Frobenius norm `1`) with real weights `w_l`, indexed by a finite type (paper §9.3). -/
def IsUnitRankOneDecomp {ι : Type*} [Fintype ι] (T : Tri d) (w : ι → ℝ) (x y z : ι → Mat d) :
    Prop :=
  (∀ l, IsUnitF (x l) ∧ IsUnitF (y l) ∧ IsUnitF (z l)) ∧ T = ∑ l, w l • rankOne (x l) (y l) (z l)

/-- The total weights `Σ_l |w_l|` of all finite decompositions of `T` into unit rank-one tensors. -/
def nuclearWeights (T : Tri d) : Set ℝ :=
  {t | ∃ (m : ℕ) (w : Fin m → ℝ) (x y z : Fin m → Mat d),
    IsUnitRankOneDecomp T w x y z ∧ t = ∑ l, |w l|}

/-- The **nuclear norm** `‖T‖_*` (paper §9.3: "the smallest total weight `Σ_l |λ_l|` of a
decomposition `Σ_l λ_l x_l ⊗ y_l ⊗ z_l` into unit rank-one tensors"), defined as the infimum of
`nuclearWeights T`. Mathlib has no tensor nuclear norm; this is the definition used for Prop.
`prop:nuclear` (Nuclear decompositions). (The paper says "smallest"; for `𝖬_d` the infimum is
attained, see `frame_isNuclearDecomp`.) -/
def nuclearNorm (T : Tri d) : ℝ := sInf (nuclearWeights T)

/-- A **nuclear decomposition** (paper §9.3): a unit rank-one decomposition whose total weight
equals the nuclear norm. -/
def IsNuclearDecomp {ι : Type*} [Fintype ι] (T : Tri d) (w : ι → ℝ) (x y z : ι → Mat d) :
    Prop :=
  IsUnitRankOneDecomp T w x y z ∧ ∑ l, |w l| = nuclearNorm T

/-- The trilinear form `S` has spectral norm at most `1`: `|S(x,y,z)| = |⟨S, x⊗y⊗z⟩| ≤ 1` for all
unit `x, y, z`. -/
def SpectralNormLeOne (S : Tri d) : Prop :=
  ∀ x y z : Mat d, IsUnitF x → IsUnitF y → IsUnitF z → |S x y z| ≤ 1

/-- `S` is a **dual certificate** for `T`: `S` has spectral norm `≤ 1` and `⟨S, T⟩ = ‖T‖_*`. This is
the notion in the sentence "`⟨𝖬_d, ·⟩`, the dual certificate" of Prop. `prop:nuclear` (Nuclear
decompositions). -/
def IsDualCertificate (S T : Tri d) : Prop :=
  SpectralNormLeOne S ∧ tpair S T = nuclearNorm T

/-- Any finite unit rank-one decomposition contributes its total weight to `nuclearWeights`
(reindexing by `Fin m`; used in the proof of Prop. `prop:nuclear` (Nuclear decompositions)). -/
lemma mem_nuclearWeights {ι : Type*} [Fintype ι] {T : Tri d} {w : ι → ℝ} {x y z : ι → Mat d}
    (h : IsUnitRankOneDecomp T w x y z) : ∑ l, |w l| ∈ nuclearWeights T := by
  classical
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, w ∘ e.symm, x ∘ e.symm, y ∘ e.symm, z ∘ e.symm,
    ⟨fun l => h.1 _, ?_⟩, ?_⟩
  · rw [h.2]
    exact (Equiv.sum_comp e.symm (fun l => w l • rankOne (x l) (y l) (z l))).symm
  · exact (Equiv.sum_comp e.symm (fun l => |w l|)).symm

/-- The total weights are bounded below by `0` (used in the proof of Prop. `prop:nuclear`). -/
lemma nuclearWeights_bddBelow (T : Tri d) : BddBelow (nuclearWeights T) :=
  ⟨0, by rintro t ⟨m, w, x, y, z, -, rfl⟩; exact Finset.sum_nonneg fun _ _ => abs_nonneg _⟩

/-- `‖T‖_* ≤` the total weight of any unit rank-one decomposition (proof of Prop. `prop:nuclear`
(Nuclear decompositions)). -/
lemma nuclearNorm_le_of_decomp {ι : Type*} [Fintype ι] {T : Tri d} {w : ι → ℝ}
    {x y z : ι → Mat d} (h : IsUnitRankOneDecomp T w x y z) : nuclearNorm T ≤ ∑ l, |w l| :=
  csInf_le (nuclearWeights_bddBelow T) (mem_nuclearWeights h)

/-- Weak duality: if `‖S‖_σ ≤ 1` then `⟨S, T⟩ ≤ Σ_l |w_l|` for every unit rank-one decomposition of
`T` (used in the proof of Prop. `prop:nuclear`). -/
lemma tpair_le_of_decomp {ι : Type*} [Fintype ι] {S T : Tri d} {w : ι → ℝ}
    {x y z : ι → Mat d} (hS : SpectralNormLeOne S) (h : IsUnitRankOneDecomp T w x y z) :
    tpair S T ≤ ∑ l, |w l| := by
  rw [h.2, map_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [map_smul, tpair_rankOne, smul_eq_mul]
  have h1 := hS _ _ _ (h.1 l).1 (h.1 l).2.1 (h.1 l).2.2
  calc w l * S (x l) (y l) (z l) ≤ |w l * S (x l) (y l) (z l)| := le_abs_self _
    _ = |w l| * |S (x l) (y l) (z l)| := abs_mul _ _
    _ ≤ |w l| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = |w l| := mul_one _

/-- Weak duality `⟨S, T⟩ ≤ ‖T‖_*` when `‖S‖_σ ≤ 1` (used in the proof of Prop. `prop:nuclear`). -/
lemma tpair_le_nuclearNorm {S T : Tri d} (hS : SpectralNormLeOne S)
    (hne : (nuclearWeights T).Nonempty) : tpair S T ≤ nuclearNorm T := by
  refine le_csInf hne ?_
  rintro t ⟨m, w, x, y, z, h, rfl⟩
  exact tpair_le_of_decomp hS h

/-- Certificate principle behind Prop. `prop:nuclear` (Nuclear decompositions): a unit rank-one
decomposition whose total weight equals `⟨S, T⟩` for some `S` of spectral norm `≤ 1` is a nuclear
decomposition, `S` is a dual certificate for `T`, and `‖T‖_*` equals that weight. -/
theorem isNuclearDecomp_of_certificate {ι : Type*} [Fintype ι] {S T : Tri d} {w : ι → ℝ}
    {x y z : ι → Mat d} (hS : SpectralNormLeOne S) (h : IsUnitRankOneDecomp T w x y z)
    (hw : ∑ l, |w l| = tpair S T) :
    IsNuclearDecomp T w x y z ∧ IsDualCertificate S T ∧ nuclearNorm T = ∑ l, |w l| := by
  have h1 := nuclearNorm_le_of_decomp h
  have h2 := tpair_le_nuclearNorm hS ⟨_, mem_nuclearWeights h⟩
  have h3 : nuclearNorm T = ∑ l, |w l| := le_antisymm h1 (hw ▸ h2)
  exact ⟨⟨h, h3.symm⟩, ⟨hS, by rw [h3, hw]⟩, h3⟩

/-- `𝖬_d` has spectral norm `≤ 1` (used in the proof of Prop. `prop:nuclear`). -/
lemma spectralNormLeOne_matMul : SpectralNormLeOne (matMul d) :=
  fun _ _ _ hx hy hz => abs_matMul_le_one hx hy hz

/-- Matrix units are Frobenius-unit vectors (used in the proof of Prop. `prop:nuclear`). -/
lemma isUnitF_Eij (i j : Fin d) : IsUnitF (Eij i j) := by
  simp [IsUnitF]

/-- The conventional algorithm `𝖬_d = Σ_{ijk} E_{ij} ⊗ E_{jk} ⊗ E_{ik}` is a unit rank-one
decomposition of total weight `d³` (cf. the remark after the proof of Prop. `prop:nuclear` (Nuclear
decompositions)). -/
theorem stdDecomp_isUnitRankOneDecomp :
    IsUnitRankOneDecomp (matMul d) (fun _ : Fin d × Fin d × Fin d => (1 : ℝ))
      (fun t => Eij t.1 t.2.1) (fun t => Eij t.2.1 t.2.2) (fun t => Eij t.1 t.2.2) := by
  refine ⟨fun _ => ⟨isUnitF_Eij _ _, isUnitF_Eij _ _, isUnitF_Eij _ _⟩, ?_⟩
  rw [matMul_eq_sum_rankOne]
  simp only [one_smul, Fintype.sum_prod_type]

/-- `‖𝖬_d‖_* = d³` (the value used in Prop. `prop:nuclear` (Nuclear decompositions); the paper cites
Derksen, Thm. 1.9 / Cor. 1.10, for `‖𝖬_{p,q,r}‖_* = pqr`; here the square case is proved directly:
the lower bound by the dual certificate `⟨𝖬_d, ·⟩` (`⟨𝖬_d, 𝖬_d⟩ = d³`, spectral norm `≤ 1`), the
upper bound by the conventional decomposition). Holds for every `d`, including `d = 0`. -/
theorem nuclearNorm_matMul : nuclearNorm (matMul d) = (d : ℝ) ^ 3 := by
  have h := isNuclearDecomp_of_certificate spectralNormLeOne_matMul
    (stdDecomp_isUnitRankOneDecomp (d := d)) (by rw [tpair_matMul_self]; simp; ring)
  rw [h.2.2]; simp; ring

/-- `⟨𝖬_d, ·⟩` is a dual certificate for `𝖬_d` (part of Prop. `prop:nuclear` (Nuclear
decompositions)). -/
theorem isDualCertificate_matMul : IsDualCertificate (matMul d) (matMul d) :=
  ⟨spectralNormLeOne_matMul, by rw [tpair_matMul_self, nuclearNorm_matMul]⟩


/-- Column vectors `ℝ^d`. -/
abbrev Vec (d : ℕ) := Fin d → ℝ

/-- **Balanced rank-one frame** (paper Def. `def:brf`), of size `ℓ` in `M_d(ℝ)`: `M_j = p_j r_jᵀ`
with unit `p_j, r_j ∈ ℝ^d`, `Σ_j M_j = 0` and `Σ_j ⟨M_j, X⟩_F M_j = (ℓ/d²) X` for all `X`.
Transported literally; a minimal local version (to be unified with the frames file, `lem:brf`).
Note: for `ℓ = 0` the literal conditions hold vacuously; results that need a genuine frame assume `0
< ℓ`. -/
structure IsBalancedRankOneFrame {ℓ : ℕ} (p r : Fin ℓ → Vec d) : Prop where
  unit_p : ∀ j, p j ⬝ᵥ p j = 1
  unit_r : ∀ j, r j ⬝ᵥ r j = 1
  balanced : ∑ j, vecMulVec (p j) (r j) = 0
  tight : ∀ X : Mat d,
    ∑ j, frobInner (vecMulVec (p j) (r j)) X • vecMulVec (p j) (r j) = ((ℓ : ℝ) / d ^ 2) • X

/-- `q_1, …, q_d` is an orthonormal family of `d` vectors in `ℝ^d`, i.e. an orthonormal basis (the
hidden basis `q_{j,1}, …, q_{j,d}` of Def. `def:config`). -/
def IsOrthonormalFamily (q : Fin d → Vec d) : Prop :=
  ∀ s t, q s ⬝ᵥ q t = if s = t then 1 else 0

/-- Completeness `Σ_s q_s q_sᵀ = I` of an orthonormal basis (used in the proof of Prop.
`prop:nuclear`). -/
lemma IsOrthonormalFamily.sum_mul {q : Fin d → Vec d} (hq : IsOrthonormalFamily q) (k l : Fin d) :
    ∑ s, q s k * q s l = if k = l then 1 else 0 := by
  let Q : Mat d := Matrix.of fun k s => q s k
  have hQ : Qᵀ * Q = 1 := by
    ext s t
    simpa [Q, Matrix.mul_apply, Matrix.one_apply, dotProduct] using hq s t
  have h : (Q * Qᵀ) k l = (1 : Mat d) k l := by rw [mul_eq_one_comm.mp hQ]
  simpa [Q, Matrix.mul_apply, Matrix.one_apply] using h

/-- Parseval: `Σ_s (v·q_s)(q_s·w) = v·w` (used in the proof of Prop. `prop:nuclear`). -/
lemma IsOrthonormalFamily.sum_dot_mul_dot {q : Fin d → Vec d} (hq : IsOrthonormalFamily q)
    (v w : Vec d) : ∑ s, (v ⬝ᵥ q s) * (q s ⬝ᵥ w) = v ⬝ᵥ w := by
  simp only [dotProduct, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  calc ∑ l, ∑ s, v k * q s k * (q s l * w l) = ∑ l, v k * w l * ∑ s, q s k * q s l := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
    _ = v k * w k := by simp [hq.sum_mul]

/-- `⟨a bᵀ, X⟩_F = aᵀ X b` (used in the proof of Prop. `prop:nuclear`). -/
lemma frobInner_vecMulVec_left (a b : Vec d) (X : Mat d) :
    frobInner (vecMulVec a b) X = a ⬝ᵥ (X *ᵥ b) := by
  simp only [frobInner, vecMulVec_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `⟨a bᵀ, c eᵀ⟩_F = (a·c)(b·e)` (used in the proof of Prop. `prop:nuclear`). -/
lemma frobInner_vecMulVec (a b c e : Vec d) :
    frobInner (vecMulVec a b) (vecMulVec c e) = (a ⬝ᵥ c) * (b ⬝ᵥ e) := by
  simp only [frobInner, vecMulVec_apply, dotProduct, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- One block of the proof of Prop. `prop:nuclear` (Nuclear decompositions): `Σ_s (pᵀ X q_s)(q_sᵀ Y
r) = ⟨p rᵀ, XY⟩_F`. -/
lemma block_sum {q : Fin d → Vec d} (hq : IsOrthonormalFamily q) (p r : Vec d) (X Y : Mat d) :
    ∑ s, frobInner (vecMulVec p (q s)) X * frobInner (vecMulVec (q s) r) Y
      = frobInner (vecMulVec p r) (X * Y) := by
  simp only [frobInner_vecMulVec_left]
  simp_rw [Matrix.dotProduct_mulVec p X]
  rw [hq.sum_dot_mul_dot, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

/-- The identity of Prop. `prop:nuclear` (Nuclear decompositions): `Σ_{j=1}^ℓ Σ_{s=1}^d (p_j
q_{j,s}ᵀ) ⊗ (q_{j,s} r_jᵀ) ⊗ (p_j r_jᵀ) = (ℓ/d²) 𝖬_d` for a balanced rank-one frame `{p_j r_jᵀ}` and
orthonormal bases `q_{j,·}` (only tightness and orthonormality are used, as in the paper's proof).
-/
theorem frame_identity {ℓ : ℕ} {p r : Fin ℓ → Vec d} (hF : IsBalancedRankOneFrame p r)
    {q : Fin ℓ → Fin d → Vec d} (hq : ∀ j, IsOrthonormalFamily (q j)) :
    ∑ j, ∑ s, rankOne (vecMulVec (p j) (q j s)) (vecMulVec (q j s) (r j)) (vecMulVec (p j) (r j))
      = ((ℓ : ℝ) / d ^ 2) • matMul d := by
  ext X Y Z
  simp only [LinearMap.sum_apply, rankOne_apply, LinearMap.smul_apply, smul_eq_mul]
  have h1 : ∀ j, ∑ s, frobInner (vecMulVec (p j) (q j s)) X * frobInner (vecMulVec (q j s) (r j)) Y
      * frobInner (vecMulVec (p j) (r j)) Z
      = frobInner (vecMulVec (p j) (r j)) (X * Y) * frobInner (vecMulVec (p j) (r j)) Z := by
    intro j
    rw [← block_sum (hq j), Finset.sum_mul]
  simp only [h1]
  have h2 := congrArg (fun A => frobB d A Z) (hF.tight (X * Y))
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    frobB_apply] at h2
  rw [h2, matMul_eq_frobInner]


/-- A nonempty balanced rank-one frame forces `d > 0` (used in the proof of Prop. `prop:nuclear`).
-/
lemma IsBalancedRankOneFrame.d_pos {ℓ : ℕ} {p r : Fin ℓ → Vec d}
    (hF : IsBalancedRankOneFrame p r) (hℓ : 0 < ℓ) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with h | h
  · subst h
    have := hF.unit_p ⟨0, hℓ⟩
    simp [dotProduct] at this
  · exact h

/-- `‖a bᵀ‖_F = |a| |b|`; unit vectors give a unit matrix (used in the proof of Prop.
`prop:nuclear`). -/
lemma isUnitF_vecMulVec {a b : Vec d} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) :
    IsUnitF (vecMulVec a b) := by
  rw [IsUnitF, frobInner_vecMulVec, ha, hb, one_mul]

/-- Members of an orthonormal family are unit vectors (used in the proof of Prop. `prop:nuclear`).
-/
lemma IsOrthonormalFamily.unit {q : Fin d → Vec d} (hq : IsOrthonormalFamily q) (s : Fin d) :
    q s ⬝ᵥ q s = 1 := by simpa using hq s s

/-- Second sentence of Prop. `prop:nuclear` (Nuclear decompositions): for a balanced rank-one frame
of size `ℓ > 0`, the identity writes `𝖬_d` as a sum of the `ℓd` unit rank-one tensors `(p_j
q_{j,s}ᵀ) ⊗ (q_{j,s} r_jᵀ) ⊗ (p_j r_jᵀ)` with weights `d²/ℓ`, of total weight `d³ = ‖𝖬_d‖_*`, so it
is a nuclear decomposition. -/
theorem frame_isNuclearDecomp {ℓ : ℕ} {p r : Fin ℓ → Vec d} (hF : IsBalancedRankOneFrame p r)
    {q : Fin ℓ → Fin d → Vec d} (hq : ∀ j, IsOrthonormalFamily (q j)) (hℓ : 0 < ℓ) :
    IsNuclearDecomp (matMul d) (fun _ : Fin ℓ × Fin d => (d : ℝ) ^ 2 / ℓ)
        (fun t => vecMulVec (p t.1) (q t.1 t.2)) (fun t => vecMulVec (q t.1 t.2) (r t.1))
        (fun t => vecMulVec (p t.1) (r t.1)) ∧
      ∑ _t : Fin ℓ × Fin d, |(d : ℝ) ^ 2 / ℓ| = (d : ℝ) ^ 3 ∧
      nuclearNorm (matMul d) = (d : ℝ) ^ 3 := by
  have hd : (d : ℝ) ≠ 0 := by have := hF.d_pos hℓ; positivity
  have hl : (ℓ : ℝ) ≠ 0 := by positivity
  have hw : ∑ _t : Fin ℓ × Fin d, |(d : ℝ) ^ 2 / ℓ| = (d : ℝ) ^ 3 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      abs_of_nonneg (by positivity), nsmul_eq_mul]
    simp only [Fintype.card_fin]
    push_cast
    field_simp
  have hdec : IsUnitRankOneDecomp (matMul d) (fun _ : Fin ℓ × Fin d => (d : ℝ) ^ 2 / ℓ)
      (fun t => vecMulVec (p t.1) (q t.1 t.2)) (fun t => vecMulVec (q t.1 t.2) (r t.1))
      (fun t => vecMulVec (p t.1) (r t.1)) := by
    refine ⟨fun t => ⟨isUnitF_vecMulVec (hF.unit_p _) ((hq _).unit _),
      isUnitF_vecMulVec ((hq _).unit _) (hF.unit_r _),
      isUnitF_vecMulVec (hF.unit_p _) (hF.unit_r _)⟩, ?_⟩
    rw [← Finset.smul_sum, Fintype.sum_prod_type, frame_identity hF hq, smul_smul,
      div_mul_div_cancel₀' , div_self, one_smul] <;> simp [hd, hl]
  have h := isNuclearDecomp_of_certificate spectralNormLeOne_matMul hdec
    (by rw [hw, tpair_matMul_self])
  exact ⟨h.1, hw, h.2.2.trans hw⟩


/-- `⟨A, B⟩_F = tr(AᵀB)` (used in the proof of Prop. `prop:nuclear`). -/
lemma frobInner_eq_trace (A B : Mat d) : frobInner A B = Matrix.trace (Aᵀ * B) := by
  simp only [frobInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

/-- `⟨A, BC⟩_F = ⟨BᵀA, C⟩_F` (used in the proof of Prop. `prop:nuclear`). -/
lemma frobInner_mul_right (A B C : Mat d) : frobInner A (B * C) = frobInner (Bᵀ * A) C := by
  simp only [frobInner_eq_trace, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc]

/-- `⟨A, BC⟩_F = ⟨ACᵀ, B⟩_F` (used in the proof of Prop. `prop:nuclear`). -/
lemma frobInner_mul_right' (A B C : Mat d) : frobInner A (B * C) = frobInner (A * Cᵀ) B := by
  simp only [frobInner_eq_trace, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

/-- `⟨Aᵀ, Bᵀ⟩_F = ⟨A, B⟩_F` (used in the proof of Prop. `prop:nuclear`). -/
lemma frobInner_transpose (A B : Mat d) : frobInner Aᵀ Bᵀ = frobInner A B := by
  simp only [frobInner, Matrix.transpose_apply]; rw [Finset.sum_comm]

/-- Equality case of Cauchy–Schwarz: `‖A‖_F ≤ 1`, `‖B‖_F = 1`, `⟨A, B⟩_F = 1` imply `A = B` (used in
the proof of Prop. `prop:nuclear`). -/
lemma eq_of_frobInner_eq_one {A B : Mat d} (hA : frobInner A A ≤ 1) (hB : frobInner B B = 1)
    (hAB : frobInner A B = 1) : A = B := by
  have h0 : frobInner (A - B) (A - B) = frobInner A A - 2 * frobInner A B + frobInner B B := by
    simp only [← frobB_apply, map_sub, LinearMap.sub_apply]
    simp only [frobB_apply, frobInner_comm B A]; ring
  have h1 : frobInner (A - B) (A - B) ≤ 0 := by rw [h0, hAB, hB]; linarith
  have h2 : frobInner (A - B) (A - B) = 0 := le_antisymm h1 (frobInner_self_nonneg _)
  rw [frobInner] at h2
  ext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg
    fun j _ => mul_self_nonneg ((A - B) i j))).mp h2 i (Finset.mem_univ _)
  have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    mul_self_nonneg ((A - B) i j))).mp hi j (Finset.mem_univ _)
  have := mul_self_eq_zero.mp hij
  rw [Matrix.sub_apply] at this; linarith

/-- A symmetric idempotent matrix of trace `1` is `v vᵀ` for a unit vector `v` (used in the proof of
the norming-set statement of Prop. `prop:nuclear` (Nuclear decompositions)). -/
lemma rank_one_of_proj (A : Mat d) (hs : Aᵀ = A) (hi : A * A = A) (ht : Matrix.trace A = 1) :
    ∃ v : Vec d, v ⬝ᵥ v = 1 ∧ A = vecMulVec v v := by
  have hsym : ∀ k l, A l k = A k l := fun k l => by
    rw [← Matrix.transpose_apply A l k, hs]
  have hAA : ∀ k l, ∑ m, A k m * A m l = A k l := fun k l => by
    rw [← Matrix.mul_apply, hi]
  obtain ⟨i, hi0⟩ : ∃ i, 0 < A i i := by
    by_contra h
    push Not at h
    have : Matrix.trace A ≤ 0 := Finset.sum_nonpos fun i _ => h i
    linarith
  set α := A i i with hα
  set c : Vec d := fun k => A k i with hc
  have hcc : ∑ k, c k * c k = α := by
    show ∑ k, c k * c k = A i i
    rw [← hAA i i]; exact Finset.sum_congr rfl fun k _ => by simp [hc, hsym]
  have hAc : ∀ k, ∑ l, A k l * c l = c k := fun k => hAA k i
  have hsq : ∑ k, ∑ l, A k l * A k l = 1 := by
    rw [← ht, Matrix.trace]
    exact Finset.sum_congr rfl fun k _ => by
      rw [Matrix.diag_apply, ← hAA k k]; exact Finset.sum_congr rfl fun l _ => by rw [hsym l k]
  have hcAc : ∑ k, ∑ l, A k l * c k * c l = α := by
    rw [← hcc]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hAc k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hα0 : α ≠ 0 := hi0.ne'
  have hexp : ∀ k l, (A k l - c k * c l / α) ^ 2
      = A k l * A k l - 2 / α * (A k l * c k * c l) + 1 / α ^ 2 * (c k * c k * (c l * c l)) := by
    intro k l; field_simp; ring
  have hzero : ∑ k, ∑ l, (A k l - c k * c l / α) ^ 2 = 0 := by
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [hcc, hsq, hcAc, ← Finset.sum_mul]
    field_simp; ring
  have hent : ∀ k l, A k l = c k * c l / α := by
    intro k l
    have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Finset.sum_nonneg
      fun l _ => sq_nonneg (A k l - c k * c l / α))).mp hzero k (Finset.mem_univ _)
    have hkl := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ =>
      sq_nonneg (A k l - c k * c l / α))).mp hk l (Finset.mem_univ _)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hkl
    linarith
  refine ⟨fun k => c k / Real.sqrt α, ?_, ?_⟩
  · simp only [dotProduct]
    have hs2 : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hi0.le
    have : ∀ k, c k / Real.sqrt α * (c k / Real.sqrt α) = c k * c k / α := by
      intro k; rw [div_mul_div_comm, hs2]
    simp only [this, ← Finset.sum_div, hcc, div_self hα0]
  · ext k l
    rw [vecMulVec_apply, hent, div_mul_div_comm, Real.mul_self_sqrt hi0.le]

/-- The **norming set** `{(x yᵀ, y zᵀ, x zᵀ) : |x| = |y| = |z| = 1}` of Prop. `prop:nuclear`
(Nuclear decompositions). -/
def normingSet (d : ℕ) : Set (Mat d × Mat d × Mat d) :=
  {T | ∃ x y z : Vec d, x ⬝ᵥ x = 1 ∧ y ⬝ᵥ y = 1 ∧ z ⬝ᵥ z = 1 ∧
    T = (vecMulVec x y, vecMulVec y z, vecMulVec x z)}

/-- The norming set of `𝖬_d` (proof of Prop. `prop:nuclear` (Nuclear decompositions)): a unit triple
attains `tr(XYZᵀ) = 1` (the maximum, by `abs_matMul_le_one`) if and only if it is `(x yᵀ, y zᵀ, x
zᵀ)` for unit vectors `x, y, z`. (The paper argues via `tr(XYZᵀ) ≤ ‖X‖_op ‖Y‖_F ‖Z‖_F`; here the
equality cases of Cauchy–Schwarz give `Z = XY`, `Y = XᵀZ`, `X = ZYᵀ`, hence `XᵀX = YYᵀ` is a
rank-one projection.) -/
theorem matMul_eq_one_iff {X Y Z : Mat d} (hX : IsUnitF X) (hY : IsUnitF Y) (hZ : IsUnitF Z) :
    matMul d X Y Z = 1 ↔ (X, Y, Z) ∈ normingSet d := by
  constructor
  · intro h
    have hXt : IsUnitF Xᵀ := by rw [IsUnitF, frobInner_transpose]; exact hX
    have hYt : IsUnitF Yᵀ := by rw [IsUnitF, frobInner_transpose]; exact hY
    -- the three equality cases of Cauchy–Schwarz
    have hZ' : X * Y = Z := by
      refine eq_of_frobInner_eq_one ?_ hZ (by rw [← matMul_eq_frobInner]; exact h)
      have := frobInner_mul_self_le X Y; rw [hX, hY] at this; linarith
    have hY' : Xᵀ * Z = Y := by
      refine eq_of_frobInner_eq_one ?_ hY ?_
      · have := frobInner_mul_self_le Xᵀ Z; rw [hXt, hZ] at this; linarith
      · rw [frobInner_comm, frobInner_mul_right, Matrix.transpose_transpose,
          ← matMul_eq_frobInner]; exact h
    have hX' : Z * Yᵀ = X := by
      refine eq_of_frobInner_eq_one ?_ hX ?_
      · have := frobInner_mul_self_le Z Yᵀ; rw [hZ, hYt] at this; linarith
      · rw [frobInner_comm, frobInner_mul_right', Matrix.transpose_transpose,
          ← matMul_eq_frobInner]; exact h
    -- the Gram matrices
    set A := Xᵀ * X with hA
    set B := Y * Yᵀ with hB
    have hAY : A * Y = Y := by rw [hA, Matrix.mul_assoc, hZ', hY']
    have hXB : X * B = X := by rw [hB, ← Matrix.mul_assoc, hZ', hX']
    have hAB1 : A * B = B := by rw [hB, ← Matrix.mul_assoc, hAY]
    have hAB2 : A * B = A := by rw [hA, Matrix.mul_assoc, hXB]
    have hAeqB : A = B := hAB2.symm.trans hAB1
    have hAA : A * A = A := by have := hAB2; rwa [← hAeqB] at this
    have hAs : Aᵀ = A := by rw [hA, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hAt : Matrix.trace A = 1 := by rw [hA, ← frobInner_eq_trace]; exact hX
    obtain ⟨v, hv, hAv⟩ := rank_one_of_proj A hAs hAA hAt
    obtain ⟨x', hx'⟩ : ∃ x', x' = X *ᵥ v := ⟨_, rfl⟩
    obtain ⟨z', hz'⟩ : ∃ z', z' = v ᵥ* Y := ⟨_, rfl⟩
    have hX1 : X = vecMulVec x' v := by
      rw [hx', ← Matrix.mul_vecMulVec, ← hAv, hAeqB, hXB]
    have hY1 : Y = vecMulVec v z' := by
      rw [hz', ← Matrix.vecMulVec_mul, ← hAv, hAY]
    have hZ1 : Z = vecMulVec x' z' := by
      rw [← hZ', hX1, hY1, Matrix.vecMulVec_mul_vecMulVec, hv, one_smul]
    refine ⟨x', v, z', ?_, hv, ?_, ?_⟩
    · have := hX; rw [IsUnitF, hX1, frobInner_vecMulVec, hv, mul_one] at this; exact this
    · have := hY; rw [IsUnitF, hY1, frobInner_vecMulVec, hv, one_mul] at this; exact this
    · rw [hX1, hY1, hZ1]
  · rintro ⟨x, y, z, hx, hy, hz, hT⟩
    simp only [Prod.mk.injEq] at hT
    obtain ⟨rfl, rfl, rfl⟩ := hT
    rw [matMul_eq_frobInner, Matrix.vecMulVec_mul_vecMulVec, hy, one_smul,
      frobInner_vecMulVec, hx, hz, one_mul]


/-- The parametrization `(x, y, z) ↦ (x yᵀ, y zᵀ, x zᵀ)` of the norming set; a neuron of `θ(𝓕)`
(Def. `def:config`) is `κ · normingMap p_j q_{j,s} r_j` in matrix coordinates. -/
def normingMap (x y z : Vec d) : Mat d × Mat d × Mat d :=
  (vecMulVec x y, vecMulVec y z, vecMulVec x z)

/-- The differential of `normingMap` at `(x, y, z)` in the direction `(x', y', z')`. -/
def normingDiff (x y z x' y' z' : Vec d) : Mat d × Mat d × Mat d :=
  (vecMulVec x' y + vecMulVec x y', vecMulVec y' z + vecMulVec y z',
    vecMulVec x' z + vecMulVec x z')

/-- Exact expansion `φ(x + t x', y + t y', z + t z') = φ(x,y,z) + t Dφ(x',y',z') + t² φ(x',y',z')`,
which certifies that `normingDiff` is the differential of `normingMap` (used for the tangent-space
statement of Prop. `prop:nuclear` (Nuclear decompositions)). -/
lemma normingMap_add_smul (x y z x' y' z' : Vec d) (t : ℝ) :
    normingMap (x + t • x') (y + t • y') (z + t • z')
      = normingMap x y z + t • normingDiff x y z x' y' z' + t ^ 2 • normingMap x' y' z' := by
  simp only [normingMap, normingDiff, Prod.mk_add_mk, Prod.smul_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ext i j <;>
    simp [vecMulVec_apply] <;> ring

/-- The tangent space of the norming set at `(x yᵀ, y zᵀ, x zᵀ)`, taken as the image under the
differential `normingDiff` of the tangent space `x^⊥ × y^⊥ × z^⊥` of the product of unit spheres
(the statement of Prop. `prop:nuclear` (Nuclear decompositions)). -/
def normingTangent (x y z : Vec d) : Set (Mat d × Mat d × Mat d) :=
  {T | ∃ x' y' z' : Vec d, x' ⬝ᵥ x = 0 ∧ y' ⬝ᵥ y = 0 ∧ z' ⬝ᵥ z = 0 ∧
    T = normingDiff x y z x' y' z'}

/-- `Ω` is skew-symmetric (an infinitesimal rotation). -/
def IsSkew (Ω : Mat d) : Prop := Ωᵀ = -Ω

/-- The gauge directions at a neuron `(X, Y, Z)` (Prop. `prop:Hgen`): the infinitesimal rotations of
`p, q, r`, i.e. the tangent directions of the `O(d)³` action `(X, Y, Z) ↦ (R₁ X R₃ᵀ, R₃ Y R₂ᵀ, R₁ Z
R₂ᵀ)` of Thm. `thm:config`(6): `(Ω₁ X − X Ω₃, Ω₃ Y − Y Ω₂, Ω₁ Z − Z Ω₂)` with `Ωᵢ` skew. Minimal
local version. -/
def gaugeAt (θ : Mat d × Mat d × Mat d) : Set (Mat d × Mat d × Mat d) :=
  {G | ∃ Ω₁ Ω₂ Ω₃ : Mat d, IsSkew Ω₁ ∧ IsSkew Ω₂ ∧ IsSkew Ω₃ ∧
    G = (Ω₁ * θ.1 - θ.1 * Ω₃, Ω₃ * θ.2.1 - θ.2.1 * Ω₂, Ω₁ * θ.2.2 - θ.2.2 * Ω₂)}

/-- The per-neuron danger space `ℝ θ_i ⊕ gauge_i` of Prop. `prop:Hgen` (scaling plus gauge
directions), in matrix coordinates. Minimal local version. -/
def dangerAt (θ : Mat d × Mat d × Mat d) : Set (Mat d × Mat d × Mat d) :=
  {D | ∃ (s : ℝ) (G : Mat d × Mat d × Mat d), G ∈ gaugeAt θ ∧ D = s • θ + G}

/-- `(Ω v)·v = 0` for skew `Ω` (used in the proof of Prop. `prop:nuclear`). -/
lemma IsSkew.dot_mulVec_self {Ω : Mat d} (h : IsSkew Ω) (v : Vec d) : (Ω *ᵥ v) ⬝ᵥ v = 0 := by
  have h1 : v ⬝ᵥ (Ω *ᵥ v) = (Ωᵀ *ᵥ v) ⬝ᵥ v := by
    rw [dotProduct_mulVec, Matrix.mulVec_transpose]
  rw [h, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm v] at h1
  linarith

/-- Every `v ⊥ p` (with `|p| = 1`) is `Ω p` for a skew `Ω`, namely `Ω = v pᵀ − p vᵀ` (used in the
proof of Prop. `prop:nuclear`). -/
lemma exists_skew_mulVec {p v : Vec d} (hp : p ⬝ᵥ p = 1) (hv : v ⬝ᵥ p = 0) :
    ∃ Ω : Mat d, IsSkew Ω ∧ Ω *ᵥ p = v := by
  refine ⟨vecMulVec v p - vecMulVec p v, ?_, ?_⟩
  · simp [IsSkew, Matrix.transpose_sub, Matrix.transpose_vecMulVec]
  · ext k
    have hv' : ∑ l, v l * p l = 0 := hv
    have hp' : ∑ l, p l * p l = 1 := hp
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, vecMulVec_apply, sub_mul,
      Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hv', hp']
    ring

/-- `vᵀ Ω = −(Ω v)ᵀ` for skew `Ω` (used in the proof of Prop. `prop:nuclear`). -/
lemma skew_vecMul {Ω : Mat d} (h : IsSkew Ω) (v : Vec d) : v ᵥ* Ω = -(Ω *ᵥ v) := by
  rw [← Matrix.mulVec_transpose, h, Matrix.neg_mulVec]

/-- The infinitesimal `O(d)³` action at a neuron `κ (p qᵀ, q rᵀ, p rᵀ)` is `κ · Dφ(Ω₁p, Ω₃q, Ω₂r)`
(used in the proof of Prop. `prop:nuclear`). -/
lemma gauge_action_eq {Ω₁ Ω₂ Ω₃ : Mat d} (h₂ : IsSkew Ω₂) (h₃ : IsSkew Ω₃) (κ : ℝ)
    (p q r : Vec d) :
    (Ω₁ * (κ • normingMap p q r).1 - (κ • normingMap p q r).1 * Ω₃,
      Ω₃ * (κ • normingMap p q r).2.1 - (κ • normingMap p q r).2.1 * Ω₂,
      Ω₁ * (κ • normingMap p q r).2.2 - (κ • normingMap p q r).2.2 * Ω₂)
      = κ • normingDiff p q r (Ω₁ *ᵥ p) (Ω₃ *ᵥ q) (Ω₂ *ᵥ r) := by
  simp only [normingMap, normingDiff, Prod.smul_mk, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, skew_vecMul h₂, skew_vecMul h₃,
    Matrix.vecMulVec_neg, smul_neg, sub_neg_eq_add, smul_add]

/-- Linearity of the differential in the direction (used in the proof of Prop. `prop:nuclear`). -/
lemma smul_normingDiff (c : ℝ) (p q r a b e : Vec d) :
    c • normingDiff p q r a b e = normingDiff p q r (c • a) (c • b) (c • e) := by
  simp only [normingDiff, Prod.smul_mk, smul_add, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul]

/-- Last sentence of Prop. `prop:nuclear` (Nuclear decompositions), per neuron: at a neuron `κ (p
qᵀ, q rᵀ, p rᵀ)` (`κ ≠ 0`, unit `p, q, r`), the danger space `ℝθ_i ⊕ gauge_i` of Prop. `prop:Hgen`
equals the scaling direction plus the tangent space of the norming set at `(p qᵀ, q rᵀ, p rᵀ)`. -/
theorem dangerAt_eq {κ : ℝ} (hκ : κ ≠ 0) {p q r : Vec d} (hp : p ⬝ᵥ p = 1) (hq : q ⬝ᵥ q = 1)
    (hr : r ⬝ᵥ r = 1) :
    dangerAt (κ • normingMap p q r)
      = {D | ∃ (s : ℝ) (T : Mat d × Mat d × Mat d), T ∈ normingTangent p q r ∧
          D = s • normingMap p q r + T} := by
  ext D
  constructor
  · rintro ⟨s, G, ⟨Ω₁, Ω₂, Ω₃, h₁, h₂, h₃, rfl⟩, rfl⟩
    refine ⟨s * κ, κ • normingDiff p q r (Ω₁ *ᵥ p) (Ω₃ *ᵥ q) (Ω₂ *ᵥ r), ?_, ?_⟩
    · rw [smul_normingDiff]
      refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;>
        simp only [smul_dotProduct, IsSkew.dot_mulVec_self, h₁, h₂, h₃, smul_zero]
    · rw [gauge_action_eq h₂ h₃, smul_smul]
  · rintro ⟨s, T, ⟨a, b, e, ha, hb, he, rfl⟩, rfl⟩
    obtain ⟨Ω₁, h₁, e₁⟩ := exists_skew_mulVec hp (v := κ⁻¹ • a)
      (by rw [smul_dotProduct, ha, smul_zero])
    obtain ⟨Ω₃, h₃, e₃⟩ := exists_skew_mulVec hq (v := κ⁻¹ • b)
      (by rw [smul_dotProduct, hb, smul_zero])
    obtain ⟨Ω₂, h₂, e₂⟩ := exists_skew_mulVec hr (v := κ⁻¹ • e)
      (by rw [smul_dotProduct, he, smul_zero])
    refine ⟨s * κ⁻¹, _, ⟨Ω₁, Ω₂, Ω₃, h₁, h₂, h₃, rfl⟩, ?_⟩
    rw [gauge_action_eq h₂ h₃, e₁, e₂, e₃, smul_normingDiff, smul_smul, smul_smul, smul_smul,
      smul_smul, mul_inv_cancel₀ hκ, one_smul, one_smul, one_smul, mul_assoc,
      inv_mul_cancel₀ hκ, mul_one]

section Group
variable {G : Type*} [Group G] [Fintype G]

/-- Hypothesis standing for the cited fact **(R2)** of the paper (orthogonality of matrix
coefficients, Serre §§2.2–2.3), specialised to a real orthogonal irreducible `ρ = ρ'` of real type:
"For irreducible unitary `ρ, ρ'`, `Σ_g ρ(g)_{ij} \overline{ρ'(g)_{kl}} = (n/d_ρ) δ_{ρρ'} δ_{ik}
δ_{jl}`." Not proved here; it is the only input used for eq. `eq:Tmatrix`. -/
def SchurOrthogonality (d : ℕ) (ρ : G → Mat d) : Prop :=
  ∀ i j k l : Fin d, ∑ g, ρ g i j * ρ g k l
    = ((Fintype.card G : ℝ) / d) * (if i = k ∧ j = l then 1 else 0)

/-- The trilinear form `Λ_χ(u, v, w) = Σ_{a,b,c} u(a) v(b) w(c) χ(abc⁻¹)` of §4.3 (paper), for the
real character `χ = tr ∘ ρ` (so `\overline{χ} = χ`). -/
def charLambda (ρ : G → Mat d) (u v w : G → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, u a * v b * w c * Matrix.trace (ρ (a * b * c⁻¹))

/-- `u_X(g) = ⟨X, ρ(g)⟩_F`, the function on `G` with matrix coordinate `X` (paper §9.2). -/
def coordFun (ρ : G → Mat d) (X : Mat d) : G → ℝ := fun g => frobInner X (ρ g)

omit [Group G] in
/-- From (R2): `Σ_g ⟨X, ρ(g)⟩_F ρ(g) = (n/d) X` (used in the proof of Prop. `prop:nuclear`). -/
lemma frame_of_schur {ρ : G → Mat d} (h : SchurOrthogonality d ρ) (X : Mat d) :
    ∑ g, coordFun ρ X g • ρ g = ((Fintype.card G : ℝ) / d) • X := by
  ext k l
  have hswap : ∑ g, (∑ i, ∑ j, X i j * ρ g i j) * ρ g k l
      = ∑ i, ∑ j, X i j * ∑ g, ρ g i j * ρ g k l := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun g _ => by ring
  rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have : ∀ c, (coordFun ρ X c • ρ c) k l = (∑ i, ∑ j, X i j * ρ c i j) * ρ c k l := fun c => rfl
  rw [Finset.sum_congr rfl fun c _ => this c, hswap]
  simp only [h _ _ k l, ite_and, mul_ite, mul_one, mul_zero]
  simp [Finset.sum_ite_irrel]
  ring


omit [Fintype G] in
/-- `χ(abc⁻¹) = tr(ρ(a) ρ(b) ρ(c)ᵀ) = 𝖬_d(ρ(a), ρ(b), ρ(c))` for orthogonal `ρ` (used in the proof
of Prop. `prop:nuclear`). -/
lemma trace_eq_matMul {ρ : G →* Mat d} (hρ : ∀ g, ρ g⁻¹ = (ρ g)ᵀ) (a b c : G) :
    Matrix.trace (ρ (a * b * c⁻¹)) = matMul d (ρ a) (ρ b) (ρ c) := by
  rw [matMul_apply, map_mul, map_mul, hρ]

/-- Eq. `eq:Tmatrix` of the paper: `Λ_χ(u_X, u_Y, u_Z) = (n/d)³ tr(XYZᵀ)`, assuming (R2)
(`SchurOrthogonality`). Used for the Lagrangian sentence of Prop. `prop:nuclear` (Nuclear
decompositions). -/
theorem charLambda_coordFun {ρ : G →* Mat d} (hρ : ∀ g, ρ g⁻¹ = (ρ g)ᵀ)
    (hR2 : SchurOrthogonality d ρ) (X Y Z : Mat d) :
    charLambda ρ (coordFun ρ X) (coordFun ρ Y) (coordFun ρ Z)
      = ((Fintype.card G : ℝ) / d) ^ 3 * matMul d X Y Z := by
  have key : charLambda ρ (coordFun ρ X) (coordFun ρ Y) (coordFun ρ Z)
      = matMul d (∑ a, coordFun ρ X a • ρ a) (∑ b, coordFun ρ Y b • ρ b)
          (∑ c, coordFun ρ Z c • ρ c) := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      charLambda, trace_eq_matMul hρ, Finset.mul_sum]
    conv_lhs => enter [2, a]; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    conv_lhs => enter [2, c]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => by ring
  rw [key, frame_of_schur hR2, frame_of_schur hR2, frame_of_schur hR2]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Third sentence of Prop. `prop:nuclear` (Nuclear decompositions): the per-neuron Lagrangian `2 μ₀
c_χ Λ_χ`, in matrix coordinates, is a multiple of `⟨𝖬_d, ·⟩` evaluated at the neuron's tensor `X ⊗ Y
⊗ Z`: `2μ₀c_χ Λ_χ(u_X, u_Y, u_Z) = 2μ₀c_χ (n/d)³ ⟨𝖬_d, X ⊗ Y ⊗ Z⟩`, for any reals `μ₀, c_χ`. Assumes
(R2) (`SchurOrthogonality`) and orthogonality of `ρ`. -/
theorem lagrangian_eq_smul_matMul {ρ : G →* Mat d} (hρ : ∀ g, ρ g⁻¹ = (ρ g)ᵀ)
    (hR2 : SchurOrthogonality d ρ) (μ₀ cχ : ℝ) (X Y Z : Mat d) :
    2 * μ₀ * cχ * charLambda ρ (coordFun ρ X) (coordFun ρ Y) (coordFun ρ Z)
      = (2 * μ₀ * cχ * ((Fintype.card G : ℝ) / d) ^ 3) * tpair (matMul d) (rankOne X Y Z) := by
  rw [tpair_rankOne, charLambda_coordFun hρ hR2]; ring

end Group

/-- The standard representation of `S₃` (`MAIS05.O56.rho`) as a monoid homomorphism. -/
def rhoHom : S3 →* Mat 2 where
  toFun := rho
  map_one' := rho_one
  map_mul' := rho_mul

/-- Sanity check: the hypothesis `SchurOrthogonality` (standing for (R2)) holds for the standard
representation of `S₃` (from `rho_schur`), so it is satisfiable in the paper's main case. -/
theorem schurOrthogonality_rho : SchurOrthogonality 2 (rhoHom : S3 → Mat 2) := by
  intro i j k l
  have hcard : (Fintype.card S3 : ℝ) = 6 := by
    rw [Fintype.card_perm, Fintype.card_fin]; norm_num
  rw [hcard, show (rhoHom : S3 → Mat 2) = rho from rfl, rho_schur, ite_and]
  split_ifs <;> norm_num

/-- The cross-check `Λ_{χ_std}(u_X, u_Y, u_Z) = 27 tr(XYZᵀ)` for the standard representation of `S₃`
(paper §4.3: "`Λ_{χ_std}(u,v,w) = 27 tr(A(u)A(v)A(w)ᵀ)`"), from `charLambda_coordFun` and the
verified (R2). Sanity check for the Lagrangian sentence of Prop. `prop:nuclear`. -/
theorem charLambda_std_S3 (X Y Z : Mat 2) :
    charLambda (rhoHom : S3 → Mat 2) (coordFun rhoHom X) (coordFun rhoHom Y) (coordFun rhoHom Z)
      = 27 * matMul 2 X Y Z := by
  rw [charLambda_coordFun (fun g => rho_inv g) schurOrthogonality_rho]
  rw [Fintype.card_perm, Fintype.card_fin]; norm_num

/-- The maximum `1` of `tr(XYZᵀ)` over unit triples is attained when `d > 0` (so the spectral norm
of `𝖬_d` is exactly `1`, as stated in the proof of Prop. `prop:nuclear`). -/
theorem exists_unit_matMul_eq_one (hd : 0 < d) :
    ∃ X Y Z : Mat d, IsUnitF X ∧ IsUnitF Y ∧ IsUnitF Z ∧ matMul d X Y Z = 1 :=
  ⟨Eij ⟨0, hd⟩ ⟨0, hd⟩, Eij ⟨0, hd⟩ ⟨0, hd⟩, Eij ⟨0, hd⟩ ⟨0, hd⟩, isUnitF_Eij _ _, isUnitF_Eij _ _,
    isUnitF_Eij _ _, matMul_single _ _ _⟩

/-- **Prop. `prop:nuclear` (Nuclear decompositions), paper `o56.tex`**, all parts except the
group-theoretic Lagrangian sentence (which is `prop_nuclear_lagrangian`). For a balanced rank-one
frame `{p_j r_jᵀ}_{j<ℓ}` in `M_d(ℝ)` with `ℓ > 0` and orthonormal bases `q_{j,·}` of `ℝ^d`:
1. `Σ_j Σ_s (p_j q_{j,s}ᵀ) ⊗ (q_{j,s} r_jᵀ) ⊗ (p_j r_jᵀ) = (ℓ/d²) 𝖬_d`;
2. this is a decomposition of `𝖬_d` into `ℓd` unit rank-one tensors with weights `d²/ℓ`, of total
   weight `d³ = ‖𝖬_d‖_*`, hence a nuclear decomposition;
3. `⟨𝖬_d, ·⟩` is a dual certificate for `𝖬_d` (spectral norm `≤ 1`, `⟨𝖬_d, 𝖬_d⟩ = ‖𝖬_d‖_*`);
4. the norming set: a unit triple attains `⟨𝖬_d, X ⊗ Y ⊗ Z⟩ = 1` iff it is `(xyᵀ, yzᵀ, xzᵀ)` with
   unit `x, y, z`; and at every neuron `κ (p_j q_{j,s}ᵀ, q_{j,s} r_jᵀ, p_j r_jᵀ)` (`κ ≠ 0`) of the
   configuration, the danger space (scaling plus gauge directions, Prop. `prop:Hgen`) is the scaling
   direction plus the tangent space of the norming set. -/
theorem prop_nuclear {ℓ : ℕ} {p r : Fin ℓ → Vec d} (hF : IsBalancedRankOneFrame p r)
    {q : Fin ℓ → Fin d → Vec d} (hq : ∀ j, IsOrthonormalFamily (q j)) (hℓ : 0 < ℓ) :
    (∑ j, ∑ s, rankOne (vecMulVec (p j) (q j s)) (vecMulVec (q j s) (r j))
        (vecMulVec (p j) (r j)) = ((ℓ : ℝ) / d ^ 2) • matMul d) ∧
    Fintype.card (Fin ℓ × Fin d) = ℓ * d ∧
    IsNuclearDecomp (matMul d) (fun _ : Fin ℓ × Fin d => (d : ℝ) ^ 2 / ℓ)
        (fun t => vecMulVec (p t.1) (q t.1 t.2)) (fun t => vecMulVec (q t.1 t.2) (r t.1))
        (fun t => vecMulVec (p t.1) (r t.1)) ∧
    ∑ _t : Fin ℓ × Fin d, |(d : ℝ) ^ 2 / ℓ| = (d : ℝ) ^ 3 ∧
    nuclearNorm (matMul d) = (d : ℝ) ^ 3 ∧
    IsDualCertificate (matMul d) (matMul d) ∧
    (∀ X Y Z : Mat d, IsUnitF X → IsUnitF Y → IsUnitF Z →
      (tpair (matMul d) (rankOne X Y Z) = 1 ↔ (X, Y, Z) ∈ normingSet d)) ∧
    (∀ (j : Fin ℓ) (s : Fin d) (κ : ℝ), κ ≠ 0 →
      dangerAt (κ • normingMap (p j) (q j s) (r j))
        = {D | ∃ (c : ℝ) (T : Mat d × Mat d × Mat d), T ∈ normingTangent (p j) (q j s) (r j) ∧
            D = c • normingMap (p j) (q j s) (r j) + T}) := by
  obtain ⟨h1, h2, h3⟩ := frame_isNuclearDecomp hF hq hℓ
  refine ⟨frame_identity hF hq, by simp, h1, h2, h3, isDualCertificate_matMul, ?_, ?_⟩
  · intro X Y Z hX hY hZ
    rw [tpair_rankOne]
    exact matMul_eq_one_iff hX hY hZ
  · intro j s κ hκ
    exact dangerAt_eq hκ (hF.unit_p j) ((hq j).unit s) (hF.unit_r j)

/-- **Prop. `prop:nuclear` (Nuclear decompositions), paper `o56.tex`**, the Lagrangian sentence:
"The per-neuron Lagrangian `2μ₀c_χΛ_χ` is a multiple of `⟨𝖬_d, ·⟩`, the dual certificate". For a
finite group `G`, an orthogonal representation `ρ : G → O(d)` satisfying (R2) (`SchurOrthogonality`,
the cited Schur orthogonality, assumed), and any reals `μ₀, c_χ`: in matrix coordinates `u = u_X, v
= u_Y, w = u_Z`, the per-neuron Lagrangian equals `2μ₀c_χ (n/d)³ ⟨𝖬_d, X ⊗ Y ⊗ Z⟩`, and `⟨𝖬_d, ·⟩`
is a dual certificate for `𝖬_d`. With the paper's multiplier `μ₀ = 1/(c_χ (n/d)² κ)` the factor is
`2(n/d)/κ`. -/
theorem prop_nuclear_lagrangian {G : Type*} [Group G] [Fintype G] {ρ : G →* Mat d}
    (hρ : ∀ g, ρ g⁻¹ = (ρ g)ᵀ) (hR2 : SchurOrthogonality d ρ) (μ₀ cχ : ℝ) :
    (∀ X Y Z : Mat d,
      2 * μ₀ * cχ * charLambda ρ (coordFun ρ X) (coordFun ρ Y) (coordFun ρ Z)
        = (2 * μ₀ * cχ * ((Fintype.card G : ℝ) / d) ^ 3) * tpair (matMul d) (rankOne X Y Z)) ∧
    IsDualCertificate (matMul d) (matMul d) ∧
    (∀ κ : ℝ, μ₀ * (cχ * ((Fintype.card G : ℝ) / d) ^ 2 * κ) = 1 →
      2 * μ₀ * cχ * ((Fintype.card G : ℝ) / d) ^ 3 = 2 * ((Fintype.card G : ℝ) / d) / κ) := by
  refine ⟨lagrangian_eq_smul_matMul hρ hR2 μ₀ cχ, isDualCertificate_matMul, ?_⟩
  intro κ hμ
  have hκ : κ ≠ 0 := by rintro rfl; simp at hμ
  rw [eq_div_iff hκ]
  linear_combination (2 * ((Fintype.card G : ℝ) / d)) * hμ

end Nuclear

end O56

end MAIS05
