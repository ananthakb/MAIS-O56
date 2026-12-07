module

public import MAIS05Research.O56Refute.General.Isotypic
public import MAIS05Research.O56Refute.General.CharBridge
public import MAIS05Research.O56Refute.QualitativePositivity

/-!
# Beyond `S₃`: the symmetry orbit of `θ(𝓕)` (`thm:config`(6))

Paper: `paper/o56.tex`, §9, `thm:config`(6):

> Let `O(d)² × O(d)^ℓ` act on `Θ_{ℓd}` by `X ↦ R₁XR_{3,j}ᵀ`, `Y ↦ R_{3,j}YR₂ᵀ`, `Z ↦ R₁ZR₂ᵀ` on
> the `V_{[ρ]}`-coordinates of the neurons of block `j`, and trivially on all other coordinates.
> This action is orthogonal, preserves `F = μ₀ Σ_𝒜 q_k`, and maps `θ(𝓕)` to `θ(R₁𝓕R₂ᵀ)` with
> rotated bases. Hence (1)–(5) hold on the whole orbit, which is a compact embedded submanifold
> of `Θ_{ℓd}`, and `H(Lθ) = L H(θ) Lᵀ` for every group element `L`.

Formalization:

* `rotAct ρ R₁ R₂ R₃ blk`: the action on **all** of `Θ_m`, defined through the orthogonal
  decomposition `ℝ^G = V_{[ρ]} ⊕ V_{[ρ]}^⟂` of `General/Isotypic.lean` (`blk i` is the block of
  neuron `i`; for `θ(𝓕)` it is `(e i).1`). The group elements are triples
  `(R₁, R₂, (R_{3,j})_j)` of orthogonal matrices.
* `inner_rotAct`, `norm_rotAct`: the action is orthogonal; `rotAct_rotAct`, `rotAct_one`: it is an
  action; `rotAct_add`, `rotAct_smul`: it is linear.
* `sum_activeSet_margin_rotAct`: it preserves `Σ_{k ∈ 𝒜_S} q_k` (hence `F = μ₀ Σ_𝒜 q_k`) for
  every conjugation-closed `S`, at every parameter.
* `Hform_rotAct`: `H(Lθ)[Lx, Lx] = H(θ)[x, x]`, the quadratic-form version of `H(Lθ) = L H(θ) Lᵀ`.
* `rotAct_config`: `L θ(𝓕) = θ(R₁𝓕R₂ᵀ)` with hidden bases `R_{3,j} q_{j,s}`.
* `orbitMap`, `orthSet`, `orbit`: the orbit is the image of the compact set `orthSet` of
  orthogonal triples (`isCompact_orthSet`) under the polynomial, hence `C^∞`, map `orbitMap`
  (`contDiff_orbitMap`), which agrees with `g ↦ L(g) θ(𝓕)` (`orbitMap_eq_rotAct`);
  `isCompact_orbit`.
* `thm_config_6_items`: every point of the orbit satisfies items (1)–(5) of `thm:config`.
* `thm_config_6`: the bundled statement.

**Difference from the paper.** "Compact embedded submanifold" is replaced by "compact image of
the compact set `O(d)^{2+ℓ}` under a `C^∞` map defined on the ambient matrix space"; Mathlib has no
embedded submanifolds of a Euclidean space and no Lie-group structure on `O(d)`, so the manifold
property itself is not stated. `General/OrbitRank.lean` proves the constant-rank property of the
orbit map along the group (`finrank_orbit_tangent`), the usual input of that manifold property.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

namespace General

variable {G : Type} [Group G] [Fintype G] {d m : ℕ} {ι : Type*} [Fintype ι]

/-! ## The action on `Θ_m` -/

/-- Left factors of the three slots `(u, v, w)`: `(R₁, R₃, R₁)`. -/
def slotA (R₁ R₃ : Matrix (Fin d) (Fin d) ℝ) : Fin 3 → Matrix (Fin d) (Fin d) ℝ := ![R₁, R₃, R₁]

/-- Right factors of the three slots `(u, v, w)`: `(R₃, R₂, R₂)`. -/
def slotB (R₂ R₃ : Matrix (Fin d) (Fin d) ℝ) : Fin 3 → Matrix (Fin d) (Fin d) ℝ := ![R₃, R₂, R₂]

variable (ρ : OrthRep G d)

/-- **The action `L(R₁, R₂, (R_{3,j}))` of `thm:config`(6)** on `Θ_m`: on neuron `i` (in block
`blk i`), `X ↦ R₁ X R_{3,blk i}ᵀ` on the `V_{[ρ]}`-coordinate of `u_i`, `Y ↦ R_{3,blk i} Y R₂ᵀ` on
that of `v_i`, `Z ↦ R₁ Z R₂ᵀ` on that of `w_i`, and the identity on the `V_{[ρ]}^⟂`-parts. -/
def rotAct (R₁ R₂ : Matrix (Fin d) (Fin d) ℝ) (R₃ : ι → Matrix (Fin d) (Fin d) ℝ)
    (blk : Fin m → ι) (θ : Param G m) : Param G m :=
  WithLp.toLp 2 fun x ↦ rotFun ρ (slotA R₁ (R₃ (blk x.1)) x.2.1) (slotB R₂ (R₃ (blk x.1)) x.2.1)
    (fun g ↦ θ (x.1, x.2.1, g)) x.2.2

variable {ρ} {R₁ R₂ : Matrix (Fin d) (Fin d) ℝ} {R₃ : ι → Matrix (Fin d) (Fin d) ℝ}
  {blk : Fin m → ι}

/-- Auxiliary lemma for `thm:config`(6) (Single-irrep configurations). -/
lemma u_rotAct (θ : Param G m) (i : Fin m) :
    u (rotAct ρ R₁ R₂ R₃ blk θ) i = rotFun ρ R₁ (R₃ (blk i)) (u θ i) := rfl

/-- Auxiliary lemma for `thm:config`(6) (Single-irrep configurations). -/
lemma v_rotAct (θ : Param G m) (i : Fin m) :
    v (rotAct ρ R₁ R₂ R₃ blk θ) i = rotFun ρ (R₃ (blk i)) R₂ (v θ i) := rfl

/-- Auxiliary lemma for `thm:config`(6) (Single-irrep configurations). -/
lemma w_rotAct (θ : Param G m) (i : Fin m) :
    w (rotAct ρ R₁ R₂ R₃ blk θ) i = rotFun ρ R₁ R₂ (w θ i) := rfl

/-- Parameters are determined by their `(u, v, w)`. (Used for `thm:config`(6) (Single-irrep
configurations).) -/
lemma param_ext {θ θ' : Param G m} (hu : ∀ i, u θ i = u θ' i) (hv : ∀ i, v θ i = v θ' i)
    (hw : ∀ i, w θ i = w θ' i) : θ = θ' := by
  ext ⟨i, k, g⟩
  fin_cases k
  · exact congrFun (hu i) g
  · exact congrFun (hv i) g
  · exact congrFun (hw i) g

/-- Auxiliary lemma for `thm:config`(6) (Single-irrep configurations). -/
lemma rotAct_add (θ h : Param G m) :
    rotAct ρ R₁ R₂ R₃ blk (θ + h) = rotAct ρ R₁ R₂ R₃ blk θ + rotAct ρ R₁ R₂ R₃ blk h := by
  refine param_ext (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [u_rotAct]; funext a; simp only [u_add, u_rotAct]
    exact congrFun (rotFun_add (ρ := ρ) _ _ (u θ i) (u h i)) a
  · rw [v_rotAct]; funext a; simp only [v_add, v_rotAct]
    exact congrFun (rotFun_add (ρ := ρ) _ _ (v θ i) (v h i)) a
  · rw [w_rotAct]; funext a; simp only [w_add, w_rotAct]
    exact congrFun (rotFun_add (ρ := ρ) _ _ (w θ i) (w h i)) a

/-- Auxiliary lemma for `thm:config`(6) (Single-irrep configurations). -/
lemma rotAct_smul (s : ℝ) (θ : Param G m) :
    rotAct ρ R₁ R₂ R₃ blk (s • θ) = s • rotAct ρ R₁ R₂ R₃ blk θ := by
  refine param_ext (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [u_rotAct]; funext a; simp only [u_smul, u_rotAct]
    exact congrFun (rotFun_smul (ρ := ρ) _ _ s (u θ i)) a
  · rw [v_rotAct]; funext a; simp only [v_smul, v_rotAct]
    exact congrFun (rotFun_smul (ρ := ρ) _ _ s (v θ i)) a
  · rw [w_rotAct]; funext a; simp only [w_smul, w_rotAct]
    exact congrFun (rotFun_smul (ρ := ρ) _ _ s (w θ i)) a

/-- Auxiliary lemma for `thm:config`(6) (Single-irrep configurations). -/
lemma rotAct_neg (θ : Param G m) :
    rotAct ρ R₁ R₂ R₃ blk (-θ) = -rotAct ρ R₁ R₂ R₃ blk θ := by
  rw [← neg_one_smul ℝ θ, rotAct_smul, neg_one_smul]

/-- Auxiliary lemma for `thm:config`(6) (Single-irrep configurations). -/
lemma rotAct_one (θ : Param G m) : rotAct ρ 1 1 (fun _ ↦ 1) blk θ = θ := by
  refine param_ext (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [u_rotAct, rotFun_one]
  · rw [v_rotAct, rotFun_one]
  · rw [w_rotAct, rotFun_one]

variable (hS : SchurOrthogonal ρ) (hd : 0 < d)
include hS hd

/-- The action is an action: `L(R₁,R₂,R₃) L(R₁',R₂',R₃') = L(R₁R₁', R₂R₂', R₃R₃')`. (Used for
`thm:config`(6) (Single-irrep configurations).) -/
theorem rotAct_rotAct (R₁' R₂' : Matrix (Fin d) (Fin d) ℝ) (R₃' : ι → Matrix (Fin d) (Fin d) ℝ)
    (θ : Param G m) :
    rotAct ρ R₁ R₂ R₃ blk (rotAct ρ R₁' R₂' R₃' blk θ)
      = rotAct ρ (R₁ * R₁') (R₂ * R₂') (fun j ↦ R₃ j * R₃' j) blk θ := by
  refine param_ext (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [u_rotAct, u_rotAct, u_rotAct, rotFun_rotFun hS hd]
  · rw [v_rotAct, v_rotAct, v_rotAct, rotFun_rotFun hS hd]
  · rw [w_rotAct, w_rotAct, w_rotAct, rotFun_rotFun hS hd]

/-- **`thm:config`(6): the action is orthogonal.** -/
theorem inner_rotAct (h₁ : R₁.transpose * R₁ = 1) (h₂ : R₂.transpose * R₂ = 1)
    (h₃ : ∀ j, (R₃ j).transpose * R₃ j = 1) (θ h : Param G m) :
    inner ℝ (rotAct ρ R₁ R₂ R₃ blk θ) (rotAct ρ R₁ R₂ R₃ blk h) = inner ℝ θ h := by
  rw [inner_param_eq, inner_param_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [u_rotAct, v_rotAct, w_rotAct]
  rw [sum_rotFun_mul hS hd h₁ (h₃ _), sum_rotFun_mul hS hd (h₃ _) h₂, sum_rotFun_mul hS hd h₁ h₂]

/-- Auxiliary lemma for `thm:config`(6) (Single-irrep configurations). -/
theorem norm_rotAct (h₁ : R₁.transpose * R₁ = 1) (h₂ : R₂.transpose * R₂ = 1)
    (h₃ : ∀ j, (R₃ j).transpose * R₃ j = 1) (θ : Param G m) :
    ‖rotAct ρ R₁ R₂ R₃ blk θ‖ = ‖θ‖ := by
  have := inner_rotAct (blk := blk) hS hd h₁ h₂ h₃ θ θ
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

/-- Per neuron: the class-function trilinear form is invariant under the rotation of the
`V_{[ρ]}`-parts. (Used for `thm:config`(6) (Single-irrep configurations).) -/
theorem trilin_rotFun {φ : G → ℝ} (hφ : ∀ g h, φ (h * g * h⁻¹) = φ g)
    (h₁ : R₁.transpose * R₁ = 1) (h₂ : R₂.transpose * R₂ = 1) {R : Matrix (Fin d) (Fin d) ℝ}
    (h₃ : R.transpose * R = 1) (U V W : G → ℝ) :
    trilin φ (rotFun ρ R₁ R U) (rotFun ρ R R₂ V) (rotFun ρ R₁ R₂ W) = trilin φ U V W := by
  have hN := hS.sum_classFun_smul φ hφ
  rw [trilin_decomp hS hd hN, trilin_decomp hS hd hN (u := U)]
  simp only [fcoef_rotFun hS hd, perpPart_rotFun hS hd]
  congr 2
  have e : R₁ * fcoef ρ W * R₂.transpose * (R * fcoef ρ V * R₂.transpose).transpose
      = R₁ * (fcoef ρ W * (fcoef ρ V).transpose) * R.transpose := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R₂.transpose R₂, h₂, Matrix.one_mul]
  rw [e, frobG_conj h₁ h₃]

/-- **`thm:config`(6): the action preserves `F = μ₀ Σ_{k ∈ 𝒜} q_k`**: for every
conjugation-closed `S` and **every** parameter `θ`, `Σ_{k ∈ 𝒜_S} q_k(Lθ) = Σ_{k ∈ 𝒜_S} q_k(θ)`. -/
theorem sum_activeSet_margin_rotAct [DecidableEq G] {S : Finset G}
    (hSc : ∀ g ∈ S, ∀ h : G, h * g * h⁻¹ ∈ S)
    (h₁ : R₁.transpose * R₁ = 1) (h₂ : R₂.transpose * R₂ = 1)
    (h₃ : ∀ j, (R₃ j).transpose * R₃ j = 1) (θ : Param G m) :
    ∑ x ∈ activeSet S, margin (rotAct ρ R₁ R₂ R₃ blk θ) x.1 x.2
      = ∑ x ∈ activeSet S, margin θ x.1 x.2 := by
  rw [sum_activeSet_margin_eq_trilin, sum_activeSet_margin_eq_trilin]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [u_rotAct, v_rotAct, w_rotAct]
  exact trilin_rotFun hS hd (nuS_conj hSc) h₁ h₂ (h₃ _) _ _ _

/-- The second-order terms of `Σ_{𝒜_S} q_k` are invariant: `Σ D₂q_k(Lθ, Lx) = Σ D₂q_k(θ, x)`. (Used
for `thm:config`(6) (Single-irrep configurations).) -/
theorem sum_activeSet_marginD2_rotAct [DecidableEq G] {S : Finset G}
    (hSc : ∀ g ∈ S, ∀ h : G, h * g * h⁻¹ ∈ S)
    (h₁ : R₁.transpose * R₁ = 1) (h₂ : R₂.transpose * R₂ = 1)
    (h₃ : ∀ j, (R₃ j).transpose * R₃ j = 1) (θ x : Param G m) :
    ∑ k ∈ activeSet S, marginD2 (rotAct ρ R₁ R₂ R₃ blk θ) (rotAct ρ R₁ R₂ R₃ blk x) k.1 k.2
      = ∑ k ∈ activeSet S, marginD2 θ x k.1 k.2 := by
  -- `Σ D₂ = (Σ q(θ + x) + Σ q(θ − x))/2 − Σ q(θ)`
  have key : ∀ θ x : Param G m, ∑ k ∈ activeSet S, marginD2 θ x k.1 k.2
      = ((∑ k ∈ activeSet S, margin (θ + x) k.1 k.2)
          + ∑ k ∈ activeSet S, margin (θ + -x) k.1 k.2) / 2
        - ∑ k ∈ activeSet S, margin θ k.1 k.2 := by
    intro θ x
    have hneg : -x = (-1 : ℝ) • x := by rw [neg_one_smul]
    simp only [margin_add, hneg, marginD1_smul, marginD2_smul, margin_smul,
      Finset.sum_add_distrib]
    simp only [← Finset.mul_sum]
    ring
  rw [key, key θ x, ← rotAct_add, ← rotAct_neg, ← rotAct_add,
    sum_activeSet_margin_rotAct hS hd hSc h₁ h₂ h₃, sum_activeSet_margin_rotAct hS hd hSc h₁ h₂ h₃,
    sum_activeSet_margin_rotAct hS hd hSc h₁ h₂ h₃]

/-- **`thm:config`(6): `H(Lθ) = L H(θ) Lᵀ`**, as an identity of quadratic forms:
`H(Lθ)[Lx, Lx] = H(θ)[x, x]` for every `θ`, `x`, with `H = 2I − μ₀ Σ_{𝒜_S} ∇²q_k`. -/
theorem Hform_rotAct [DecidableEq G] {S : Finset G} (hSc : ∀ g ∈ S, ∀ h : G, h * g * h⁻¹ ∈ S)
    (h₁ : R₁.transpose * R₁ = 1) (h₂ : R₂.transpose * R₂ = 1)
    (h₃ : ∀ j, (R₃ j).transpose * R₃ j = 1) (μ₀ : ℝ) (θ x : Param G m) :
    Hform μ₀ (activeSet S) (rotAct ρ R₁ R₂ R₃ blk θ) (rotAct ρ R₁ R₂ R₃ blk x)
      = Hform μ₀ (activeSet S) θ x := by
  rw [Hform, Hform, norm_rotAct hS hd h₁ h₂ h₃,
    sum_activeSet_marginD2_rotAct hS hd hSc h₁ h₂ h₃]

omit hS hd in
/-- Orthogonal matrices preserve orthonormality of a family of vectors. (Used for `thm:config`(6)
(Single-irrep configurations).) -/
lemma orthonormal_mulVec {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.transpose * R = 1)
    {q : Fin d → Fin d → ℝ} (hq : ∀ s s', ∑ k, q s k * q s' k = if s = s' then 1 else 0) :
    ∀ s s', ∑ k, R.mulVec (q s) k * R.mulVec (q s') k = if s = s' then 1 else 0 := by
  intro s s'
  have h1 : ∑ k, R.mulVec (q s) k * R.mulVec (q s') k = (R.mulVec (q s)) ⬝ᵥ (R.mulVec (q s')) := by
    simp [dotProduct]
  rw [h1, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.mulVec_transpose, hR,
    Matrix.transpose_one, Matrix.one_mulVec, ← hq s s']
  simp [dotProduct]

/-- **`thm:config`(6): `L θ(𝓕) = θ(R₁𝓕R₂ᵀ)` with rotated hidden bases** `R_{3,j} q_{j,s}`. (No
orthogonality is needed for this identity.) -/
theorem rotAct_config (κ : ℝ) (p r : ι → Fin d → ℝ) (q : ι → Fin d → Fin d → ℝ)
    (e : Fin m ≃ ι × Fin d) :
    rotAct ρ R₁ R₂ R₃ (fun i ↦ (e i).1) (config ρ κ p r q e)
      = config ρ κ (fun j ↦ R₁.mulVec (p j)) (fun j ↦ R₂.mulVec (r j))
          (fun j s ↦ (R₃ j).mulVec (q j s)) e := by
  refine param_ext (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [u_rotAct, u_config_coef, u_config_coef, rotFun_coef hS hd, Matrix.mul_smul, Matrix.smul_mul,
      BalancedRankOneFrame.rankOne_mulVec]
  · rw [v_rotAct, v_config_coef, v_config_coef, rotFun_coef hS hd, Matrix.mul_smul, Matrix.smul_mul,
      BalancedRankOneFrame.rankOne_mulVec]
  · rw [w_rotAct, w_config_coef, w_config_coef, rotFun_coef hS hd, Matrix.mul_smul, Matrix.smul_mul,
      BalancedRankOneFrame.rankOne_mulVec]

/-! ## The orbit -/

omit hS hd

/-- The ambient space of the group elements `(R₁, R₂, (R_{3,j})_{j ∈ ι})`, with matrices written
as arrays `Fin d → Fin d → ℝ` (so that it carries its standard normed-space structure). -/
abbrev Amb (ι : Type*) (d : ℕ) : Type _ :=
  ((Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ)) × (ι → Fin d → Fin d → ℝ)

/-- `R ∈ O(d)`, written as `Rᵀ R = 1`. -/
def IsOrth (R : Fin d → Fin d → ℝ) : Prop := (Matrix.of R).transpose * Matrix.of R = 1

/-- The group `O(d)² × O(d)^ℓ` as a subset of the ambient space. -/
def orthSet (ι : Type*) (d : ℕ) : Set (Amb ι d) :=
  {g | IsOrth g.1.1 ∧ IsOrth g.1.2 ∧ ∀ j, IsOrth (g.2 j)}

/-- Auxiliary lemma for `thm:config`(6) (Single-irrep configurations). -/
lemma IsOrth.mem {R : Fin d → Fin d → ℝ} (h : IsOrth R) :
    Matrix.of R ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
  (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).2 h

/-- Auxiliary lemma for `thm:config`(6) (Single-irrep configurations). -/
lemma isCompact_isOrth : IsCompact {R : Fin d → Fin d → ℝ | IsOrth R} := by
  have hbox : IsCompact (Set.univ.pi fun _ : Fin d ↦ Set.univ.pi fun _ : Fin d ↦
      Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset ?_ ?_
  · have hc : Continuous fun R : Fin d → Fin d → ℝ ↦ (Matrix.of R).transpose * Matrix.of R :=
      (continuous_id.matrix_transpose).matrix_mul continuous_id
    exact isClosed_eq hc continuous_const
  · intro R hR
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    intro i j
    have hjj := congrFun (congrFun hR j) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply_eq]
      at hjj
    have hle : R i j ^ 2 ≤ 1 := by
      rw [← hjj, sq]
      exact Finset.single_le_sum (f := fun k ↦ R k j * R k j) (fun k _ ↦ mul_self_nonneg _)
        (Finset.mem_univ i)
    constructor <;> nlinarith [sq_nonneg (R i j - 1), sq_nonneg (R i j + 1)]

/-- The group `O(d)² × O(d)^ℓ` is compact.
(Used for `thm:config`(6) (Single-irrep configurations).) -/
theorem isCompact_orthSet : IsCompact (orthSet ι d) := by
  have h := ((isCompact_isOrth (d := d)).prod (isCompact_isOrth (d := d))).prod
    (isCompact_univ_pi fun _ : ι ↦ isCompact_isOrth (d := d))
  convert h using 1
  ext g
  simp [orthSet, Set.mem_prod, Set.mem_pi, and_assoc]

variable (ρ) in
/-- **The orbit map** `g = (R₁, R₂, (R_{3,j})) ↦ θ(R₁𝓕R₂ᵀ)` with hidden bases `R_{3,j} q_{j,s}`,
defined on the whole ambient space. On `O(d)² × O(d)^ℓ` it is `g ↦ L(g) θ(𝓕)`
(`orbitMap_eq_rotAct`). -/
def orbitMap (κ : ℝ) (p r : ι → Fin d → ℝ) (q : ι → Fin d → Fin d → ℝ) (e : Fin m ≃ ι × Fin d)
    (g : Amb ι d) : Param G m :=
  config ρ κ (fun j ↦ (Matrix.of g.1.1).mulVec (p j)) (fun j ↦ (Matrix.of g.1.2).mulVec (r j))
    (fun j s ↦ (Matrix.of (g.2 j)).mulVec (q j s)) e

variable (ρ) in
/-- **The orbit** of `θ(𝓕)` under `O(d)² × O(d)^ℓ`. -/
def orbit (κ : ℝ) (p r : ι → Fin d → ℝ) (q : ι → Fin d → Fin d → ℝ) (e : Fin m ≃ ι × Fin d) :
    Set (Param G m) :=
  orbitMap ρ κ p r q e '' orthSet ι d

variable {κ : ℝ} {p r : ι → Fin d → ℝ} {q : ι → Fin d → Fin d → ℝ} {e : Fin m ≃ ι × Fin d}

include hS hd in
/-- On the group, the orbit map is `g ↦ L(g) θ(𝓕)`. (Used for `thm:config`(6) (Single-irrep
configurations).) -/
theorem orbitMap_eq_rotAct (g : Amb ι d) :
    orbitMap ρ κ p r q e g = rotAct ρ (Matrix.of g.1.1) (Matrix.of g.1.2)
      (fun j ↦ Matrix.of (g.2 j)) (fun i ↦ (e i).1) (config ρ κ p r q e) :=
  (rotAct_config hS hd κ p r q e).symm

/-- The identity element. -/
def oneAmb : Amb ι d := ((fun i j ↦ if i = j then 1 else 0, fun i j ↦ if i = j then 1 else 0),
  fun _ i j ↦ if i = j then 1 else 0)

/-- Auxiliary lemma for `thm:config`(6) (Single-irrep configurations). -/
lemma oneAmb_mem : (oneAmb : Amb ι d) ∈ orthSet ι d := by
  have h : IsOrth (d := d) (fun i j ↦ if i = j then 1 else 0) := by
    simp only [IsOrth]
    rw [show Matrix.of (fun i j : Fin d ↦ if i = j then (1 : ℝ) else 0) = 1 from rfl]
    simp
  exact ⟨h, h, fun _ ↦ h⟩

/-- Auxiliary lemma for `thm:config`(6) (Single-irrep configurations). -/
lemma orbitMap_oneAmb : orbitMap ρ κ p r q e oneAmb = config ρ κ p r q e := by
  simp only [orbitMap, oneAmb]
  rw [show Matrix.of (fun i j : Fin d ↦ if i = j then (1 : ℝ) else 0) = 1 from rfl]
  simp

/-- `θ(𝓕)` lies on its orbit. (Used for `thm:config`(6) (Single-irrep configurations).) -/
lemma config_mem_orbit : config ρ κ p r q e ∈ orbit ρ κ p r q e :=
  ⟨oneAmb, oneAmb_mem, orbitMap_oneAmb⟩

/-- **The orbit map is `C^∞`** (it is polynomial in the entries of `R₁, R₂, R_{3,j}`). (Used for
`thm:config`(6) (Single-irrep configurations).) -/
theorem contDiff_orbitMap : ContDiff ℝ ⊤ (orbitMap ρ κ p r q e) := by
  rw [contDiff_piLp]
  rintro ⟨i, k, a⟩
  fin_cases k <;>
  · simp only [orbitMap, config, PiLp.toLp_apply, configUVW, bilin, Matrix.mulVec, dotProduct,
      Matrix.of_apply]
    simp
    fun_prop

/-- **The orbit is compact.** (Used for `thm:config`(6) (Single-irrep configurations).) -/
theorem isCompact_orbit : IsCompact (orbit ρ κ p r q e) :=
  isCompact_orthSet.image (contDiff_orbitMap.continuous)

/-- Every point of the orbit is a configuration `θ(𝓕')` for a balanced rank-one frame `𝓕'`
(`lem:brf`(d)) and orthonormal hidden bases. -/
theorem exists_config_of_mem_orbit (hF : BalancedRankOneFrame p r)
    (hq : ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0)
    {θ : Param G m} (hθ : θ ∈ orbit ρ κ p r q e) :
    ∃ (p' r' : ι → Fin d → ℝ) (q' : ι → Fin d → Fin d → ℝ), BalancedRankOneFrame p' r' ∧
      (∀ j s s', ∑ k, q' j s k * q' j s' k = if s = s' then 1 else 0) ∧
      θ = config ρ κ p' r' q' e := by
  obtain ⟨g, ⟨h₁, h₂, h₃⟩, rfl⟩ := hθ
  exact ⟨_, _, _, hF.orthogonal h₁.mem h₂.mem, fun j ↦ orthonormal_mulVec (h₃ j) (hq j), rfl⟩

/-! ## Items (1)–(5) on the orbit, and the bundled statement -/

section Items

variable [DecidableEq G] [Nontrivial G] [Nonempty ι]

/-- **`thm:config` items (1)–(5) at a configuration**, bundled: (1) the logits;
(2) the margins, `1` on `𝒜` and `≥ 1 + C₀` off `𝒜`, `C₀ > 0`; (3) the norm and `γ̄`;
(4) `ℓ̃ = f`, `b_{[ρ]} = 1`, `b_T = 0` for `T ∈ 𝓡(G) ∖ {[ρ]}`; (5) uniform KKT. -/
def ConfigItems (ρ : OrthRep G d) (κ : ℝ) (ℓ : ℕ) (θ : Param G m) : Prop :=
  (∀ a b c, logit .quad θ a b c = chi ρ (a * b * c⁻¹) / ((d : ℝ) - chiMax ρ)) ∧
  (∀ x : (G × G) × G, margin θ x.1 x.2
      = ((d : ℝ) - chi ρ (x.1.1 * x.1.2 * x.2⁻¹)) / ((d : ℝ) - chiMax ρ)) ∧
  (∀ x ∈ activeSet (Smax ρ), margin θ x.1 x.2 = 1) ∧
  (0 < C0 ρ ∧ ∀ x ∈ marginSet G, x ∉ activeSet (Smax ρ) → 1 + C0 ρ ≤ margin θ x.1 x.2) ∧
  (‖θ‖ ^ 2 = 3 * Fintype.card G * ℓ * κ ^ 2 ∧
    gammaBar θ = (3 * Fintype.card G * ℓ * κ ^ 2 : ℝ) ^ (-(3 / 2 : ℝ))) ∧
  (∀ x, centeredLogit .quad θ x = chi ρ (x.1 * x.2.1 * x.2.2⁻¹) / ((d : ℝ) - chiMax ρ)) ∧
  classWeight .quad θ (conjClass (chiC ρ)) = 1 ∧
  (∀ T ∈ RG G, T ≠ conjClass (chiC ρ) → classWeight .quad θ T = 0) ∧
  IsUniformKKT θ (activeSet (Smax ρ)) (mu0 ρ κ)

/-- `thm:config` (1)–(5) hold at every `θ(𝓕)` (with exactly the paper's hypotheses). -/
theorem configItems_config (hS : SchurOrthogonal ρ) (hinj : Function.Injective ρ) (hd : 2 ≤ d)
    (hF : BalancedRankOneFrame p r)
    (hq : ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0)
    (hκ : κ ^ 3 = (d : ℝ) ^ 2 / (2 * Fintype.card ι * ((d : ℝ) - chiMax ρ))) :
    ConfigItems ρ κ (Fintype.card ι) (config ρ κ p r q e) := by
  have hd0 : 0 < d := by omega
  exact ⟨thm_config_1 hinj hd0 hF hq hκ, thm_config_2_eq hinj hd0 hF hq hκ,
    fun x hx ↦ thm_config_2_active hinj hd0 hF hq hκ hx,
    ⟨C0_pos ρ hinj, fun x hx hA ↦ (thm_config_2_slack hinj hd0 hF hq hκ hx hA).2⟩,
    thm_config_3 hS hinj hd0 hF hq hκ, thm_config_4_centered hS hinj hd hF hq hκ,
    thm_config_4_rho hS hinj hd hF hq hκ,
    fun T hT hTne ↦ thm_config_4_other' hS hinj hd hF hq hκ hT hTne,
    thm_config_5 hS hinj hd0 hF hq hκ⟩

/-- **`thm:config`(6), "(1)–(5) hold on the whole orbit".** -/
theorem configItems_of_mem_orbit (hS : SchurOrthogonal ρ) (hinj : Function.Injective ρ)
    (hd : 2 ≤ d) (hF : BalancedRankOneFrame p r)
    (hq : ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0)
    (hκ : κ ^ 3 = (d : ℝ) ^ 2 / (2 * Fintype.card ι * ((d : ℝ) - chiMax ρ)))
    {θ : Param G m} (hθ : θ ∈ orbit ρ κ p r q e) : ConfigItems ρ κ (Fintype.card ι) θ := by
  obtain ⟨p', r', q', hF', hq', rfl⟩ := exists_config_of_mem_orbit hF hq hθ
  exact configItems_config hS hinj hd hF' hq' hκ

/-- **Theorem `thm:config`(6)** ("Single-irrep configurations", item 6). Let `ρ : G → O(d)` be a
faithful orthogonal representation of real type (`SchurOrthogonal ρ`), `d ≥ 2`, `𝓕` a balanced
rank-one frame with orthonormal hidden bases and `κ³ = d²/(2ℓ(d − χ_max))`. For every group
element `L = L(R₁, R₂, (R_{3,j}))` of `O(d)² × O(d)^ℓ`:
* `L` is orthogonal on `Θ_{ℓd}`;
* `L` preserves `Σ_{k ∈ 𝒜} q_k` at every parameter (hence `F = μ₀ Σ_𝒜 q_k`);
* `L θ(𝓕) = θ(R₁𝓕R₂ᵀ)` with rotated hidden bases, a point of the orbit;
* `H(Lθ)[Lx, Lx] = H(θ)[x, x]` for all `θ, x` (`H(Lθ) = L H(θ) Lᵀ`);
and the orbit is compact, is the image of the compact group under the `C^∞` map `orbitMap`,
and (1)–(5) hold at each of its points. -/
theorem thm_config_6 (hS : SchurOrthogonal ρ) (hinj : Function.Injective ρ) (hd : 2 ≤ d)
    (hF : BalancedRankOneFrame p r)
    (hq : ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0)
    (hκ : κ ^ 3 = (d : ℝ) ^ 2 / (2 * Fintype.card ι * ((d : ℝ) - chiMax ρ))) :
    (∀ g ∈ orthSet ι d,
      let L := rotAct ρ (Matrix.of g.1.1) (Matrix.of g.1.2) (fun j ↦ Matrix.of (g.2 j))
        (fun i ↦ (e i).1)
      (∀ θ h : Param G m, inner ℝ (L θ) (L h) = inner ℝ θ h) ∧
      (∀ θ : Param G m, ∑ x ∈ activeSet (Smax ρ), margin (L θ) x.1 x.2
        = ∑ x ∈ activeSet (Smax ρ), margin θ x.1 x.2) ∧
      L (config ρ κ p r q e) = orbitMap ρ κ p r q e g ∧
      L (config ρ κ p r q e) ∈ orbit ρ κ p r q e ∧
      (∀ μ₀ (θ x : Param G m), Hform μ₀ (activeSet (Smax ρ)) (L θ) (L x)
        = Hform μ₀ (activeSet (Smax ρ)) θ x)) ∧
    IsCompact (orbit ρ κ p r q e) ∧ ContDiff ℝ ⊤ (orbitMap ρ κ p r q e) ∧
    orbit ρ κ p r q e = orbitMap ρ κ p r q e '' orthSet ι d ∧
    ∀ θ ∈ orbit ρ κ p r q e, ConfigItems ρ κ (Fintype.card ι) θ := by
  have hd0 : 0 < d := by omega
  refine ⟨fun g hg ↦ ?_, isCompact_orbit, contDiff_orbitMap, rfl,
    fun θ hθ ↦ configItems_of_mem_orbit hS hinj hd hF hq hκ hθ⟩
  obtain ⟨h₁, h₂, h₃⟩ := hg
  refine ⟨inner_rotAct hS hd0 h₁ h₂ h₃, sum_activeSet_margin_rotAct hS hd0 (Smax_conj ρ) h₁ h₂ h₃,
    (orbitMap_eq_rotAct hS hd0 g).symm, ?_,
    fun μ₀ ↦ Hform_rotAct hS hd0 (Smax_conj ρ) h₁ h₂ h₃ μ₀⟩
  rw [← orbitMap_eq_rotAct hS hd0 g]
  exact ⟨g, ⟨h₁, h₂, h₃⟩, rfl⟩

end Items

end General

end O56

end MAIS05
