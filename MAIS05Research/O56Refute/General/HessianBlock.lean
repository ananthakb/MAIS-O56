module

public import MAIS05Research.O56Refute.General.HessianSpectrum
public import MAIS05Research.O56Refute.General.NuclearBridge

/-!
# Beyond `S₃`, part 10: `prop:Hgen` ("Hessian spectrum") on the network

Paper: `paper/o56.tex`, §9 `prop:Hgen` and its proof in Appendix F. The matrix-level spectral
computation is `General/HessianSpectrum.lean`; this file transports it to `Θ` at `θ = θ(𝓕)`
(`config ρ κ p r q e`, with `μ₀ = mu0 ρ κ` and `𝒜 = activeSet (Smax ρ)` of `thm:config`).

**Statement of `prop:Hgen`, and where each part is.**
1. "`H(θ)` is block diagonal over the `ℓd` neurons and `H = 2I` outside `V_{[ρ]}³`":
   `lagHess_eq_inner_hessVec` (`hᵀ H k = ⟪hessVec h, k⟫` with
   `hessVec = Σ_i E_i ∘ hessOp N_i ∘ π_i + 2(id − Σ_i E_i π_i)`); see also `lagHess_offdiag` and
   `cor_2I_hess` (`General/Hessian.lean`). Here `E_i = neuronEmb ρ i : M_d(ℝ)³ → Θ`,
   `(X,Y,Z) ↦ (u_X, u_Y, u_Z)` on neuron `i`, `π_i = blockProj ρ i`.
2. "In orthonormal coordinates on `V_{[ρ]}³ ≅ M_d(ℝ)³` the block of each neuron has eigenvalues
   `−2 (×1), 0 (×3(d−1)), 4 (×(3d−1)), 2 (×3(d−1)²)`": `lagHess_neuronEmb`
   (`H E_i = E_i hessOp N_i`),
   `hessOp_spectrum` (matrix level) and `prop_Hgen_block` (on `Θ`: `finrank` of
   `eigenspace (hessVec) μ ⊓ range E_i` is `1, 3(d−1), 3d−1, 3(d−1)²` for `μ = −2, 0, 4, 2`, and
   the intersection is `⊥` for every other `μ`). Multiplicities are dimensions of eigenspaces of a
   self-adjoint operator (`inner3_hessOp_symm`), so geometric = algebraic multiplicity.
3. "The `−2`-eigenvector is the neuron itself": `hessVec θ_i = −2 θ_i` (in `prop_Hgen_block`), and
   `hess_neuron_config` (`General/Hessian.lean`).
4. "The `0`-eigenvectors are the infinitesimal rotations of `p, q, r`": `eigenspace 0 ⊓ range E_i =
   E_i(gaugeSpace)` (in `prop_Hgen_block`) and `gaugeAt_eq_gaugeSpace` (`gaugeSpace` =
   `Nuclear.gaugeAt (κ N_i)`, the tangent directions of the `O(d)³` action of `thm:config`(6)).
5. "`H ≥ 2` off the danger space `D = ⊕_i(ℝθ_i ⊕ gauge_i)` of dimension `ℓd(3d−2)`":
   `dangerSpace`, `finrank_dangerSpace_config`, `lagHess_ge_two_of_perp_danger`
   (`h ⊥ D ⇒ hᵀHh ≥ 2‖h‖²`); `mem_dangerSpace_iff` writes `D` through `Nuclear.dangerAt`, which is
   the tangent space of the norming set plus the scaling (`Nuclear.dangerAt_eq`, `dangerAt_eq_sup`).
6. "On the normal space, the negative directions are the `ℓd − 1` mass transfers `Σ ξ_i θ_i`,
   `Σ ξ_i = 0`": `massSpace`, `finrank_massSpace` (`= ℓd − 1`), `inner_massMap_config`
   (`⟪Σ ξ_i θ_i, θ⟫ = 3(n/d)κ² Σ ξ_i`, so `⊥ θ` iff `Σ ξ_i = 0`), `lagHess_massMap` (they are
   `−2`-eigenvectors), `inner_massMap_gauge` (orthogonal to the gauge directions),
   `eigenspace_neg_two_hessVec` (the `−2`-eigenspace of `H` is `span{θ_i}`, and
   `{h ⊥ θ : H h = −2h} = massSpace`), `lagHess_nonneg_of_perp_neurons` (`H ≥ 0` on
   `span{θ_i}^⊥`). Since `θ` is a `−2`-eigenvector, `θ^⊥` is `H`-invariant, and these say that the
   negative part of `H` on `θ^⊥` is exactly `massSpace` (eigenvalue `−2`).

**Differences from the paper (all recorded).**
* The paper states the proposition "at every point of the orbit of `thm:config`(6)". Here it is
  proved at every configuration `θ(𝓕)` (any balanced rank-one frame, any orthonormal hidden bases,
  any enumeration `e`). The orbit is formalized in `General/Orbit.lean` (`orbit`, `rotAct`), and
  `exists_config_of_mem_orbit` there shows that every orbit point is such a configuration
  `θ(𝓕')`, so the statements below apply at every orbit point by composition with it. The
  property "embedded submanifold" of the orbit is not formalized (see `General/Orbit.lean` and
  `General/OrbitRank.lean`).
* "Irreducible of real type" is the hypothesis `SchurOrthogonal ρ` (Schur orthogonality, the
  convention of `General/Rep.lean`); "faithful" is `Function.Injective ρ`; the paper's `d ≥ 2` is
  weakened to `0 < d` (for `d = 1` the multiplicities read `1, 0, 2, 0`).
* "Orthonormal coordinates": we use the matrix coordinates `(X, Y, Z)`, in which
  `⟪E_i g, E_i h⟫ = (n/d) ⟪g, h⟫_F` (`inner_neuronEmb_neuronEmb`); the operator `hessOp N_i` is the
  same in matrix and in orthonormal coordinates (they differ by the scalar `√(n/d)`).
* The Hessian `H(θ)` is the bilinear form `lagHess` of `General/Hessian.lean`; the operator
  statements use its representing operator `hessVec` (`lagHess_eq_inner_hessVec`).
* `dim D = ℓd(3d−2)` and `ℓd − 1` are stated with natural-number subtraction
  (`Fintype.card ι * d * (3 * d - 2)`, `Fintype.card ι * d - 1`), exact since `d ≥ 1`, `ℓ ≥ 1`.
* "Normal space" is read as `θ^⊥` (as in the paper's proof).

**Elsewhere.** The `S₃` remark after the proof (spectrum `{−2, 0³, 2⁹, 4⁵}` of the full
`3n`-dimensional neuron block, danger space of dimension `40`) is `prop_Hgen_S3`
(`General/HgenFullBlock.lean`); the full-block spectrum is `prop_Hgen_fullBlock`; the negative
directions and the orbit form are in `General/HgenNegative.lean`.
-/
@[expose] public noncomputable section

open Finset Matrix

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

namespace General

open Nuclear (Mat Vec frobInner normingMap)

variable {G : Type} [Group G] [Fintype G] {d m : ℕ}

/-! ## The embedding of one neuron's `V_{[ρ]}³` -/

/-- `u_{X+Y} = u_X + u_Y`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma coefM_add (ρ : OrthRep G d) (X Y : Mat d) (g : G) :
    coef ρ (X + Y) g = coef ρ X g + coef ρ Y g := by
  simp only [coef, frobG, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- `u_{cX} = c u_X`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma coefM_smul (ρ : OrthRep G d) (c : ℝ) (X : Mat d) (g : G) :
    coef ρ (c • X) g = c * coef ρ X g := by
  simp only [coef, frobG, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- `u_0 = 0`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma coefM_zero (ρ : OrthRep G d) (g : G) : coef ρ 0 g = 0 := by
  simp [coef, frobG]

/-- The three slots `(X, Y, Z)` of `h ∈ M_d(ℝ)³`. -/
def slotMat (h : Trip d) : Fin 3 → Mat d := ![h.1, h.2.1, h.2.2]

/-- The embedding `(X, Y, Z) ↦ (u_X, u_Y, u_Z)` of `M_d(ℝ)³` onto the `V_{[ρ]}³` coordinates of
neuron `i` (all other coordinates `0`); `u_X(g) = ⟨X, ρ(g)⟩_F`. -/
def neuronEmb (ρ : OrthRep G d) (i : Fin m) : Trip d →ₗ[ℝ] Param G m where
  toFun h := WithLp.toLp 2 fun x ↦ if x.1 = i then coef ρ (slotMat h x.2.1) x.2.2 else 0
  map_add' h k := by
    ext ⟨l, s, g⟩
    simp only [PiLp.add_apply]
    split_ifs
    · fin_cases s <;> simp [slotMat, coefM_add]
    · simp
  map_smul' c h := by
    ext ⟨l, s, g⟩
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · fin_cases s <;> simp [slotMat, coefM_smul]
    · simp

/-- The `u`-slot of `E_i h`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma u_neuronEmb (ρ : OrthRep G d) (i j : Fin m) (h : Trip d) (a : G) :
    u (neuronEmb ρ i h) j a = if j = i then coef ρ h.1 a else 0 := by
  simp [u, neuronEmb, slotMat]

/-- The `v`-slot of `E_i h`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma v_neuronEmb (ρ : OrthRep G d) (i j : Fin m) (h : Trip d) (a : G) :
    v (neuronEmb ρ i h) j a = if j = i then coef ρ h.2.1 a else 0 := by
  simp [v, neuronEmb, slotMat]

/-- The `w`-slot of `E_i h`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma w_neuronEmb (ρ : OrthRep G d) (i j : Fin m) (h : Trip d) (a : G) :
    w (neuronEmb ρ i h) j a = if j = i then coef ρ h.2.2 a else 0 := by
  simp [w, neuronEmb, slotMat]

/-- The `u`-slot of `E_i h` at neuron `i` is `u_X`. (Used in the proof of `prop:Hgen` ("Hessian
spectrum").) -/
lemma u_neuronEmb_self (ρ : OrthRep G d) (i : Fin m) (h : Trip d) :
    u (neuronEmb ρ i h) i = coef ρ h.1 := funext fun a ↦ by simp [u_neuronEmb]

/-- The `v`-slot of `E_i h` at neuron `i` is `u_Y`. (Used in the proof of `prop:Hgen` ("Hessian
spectrum").) -/
lemma v_neuronEmb_self (ρ : OrthRep G d) (i : Fin m) (h : Trip d) :
    v (neuronEmb ρ i h) i = coef ρ h.2.1 := funext fun a ↦ by simp [v_neuronEmb]

/-- The `w`-slot of `E_i h` at neuron `i` is `u_Z`. (Used in the proof of `prop:Hgen` ("Hessian
spectrum").) -/
lemma w_neuronEmb_self (ρ : OrthRep G d) (i : Fin m) (h : Trip d) :
    w (neuronEmb ρ i h) i = coef ρ h.2.2 := funext fun a ↦ by simp [w_neuronEmb]

/-- `E_i h` vanishes on the `u`-slot of the other neurons. (Used in the proof of `prop:Hgen`
("Hessian spectrum").) -/
lemma u_neuronEmb_ne (ρ : OrthRep G d) {i j : Fin m} (hji : j ≠ i) (h : Trip d) :
    u (neuronEmb ρ i h) j = 0 := funext fun a ↦ by simp [u_neuronEmb, hji]

/-- `E_i h` vanishes on the `v`-slot of the other neurons. (Used in the proof of `prop:Hgen`
("Hessian spectrum").) -/
lemma v_neuronEmb_ne (ρ : OrthRep G d) {i j : Fin m} (hji : j ≠ i) (h : Trip d) :
    v (neuronEmb ρ i h) j = 0 := funext fun a ↦ by simp [v_neuronEmb, hji]

/-- `E_i h` vanishes on the `w`-slot of the other neurons. (Used in the proof of `prop:Hgen`
("Hessian spectrum").) -/
lemma w_neuronEmb_ne (ρ : OrthRep G d) {i j : Fin m} (hji : j ≠ i) (h : Trip d) :
    w (neuronEmb ρ i h) j = 0 := funext fun a ↦ by simp [w_neuronEmb, hji]

/-- The pairing of the embedded neuron with an arbitrary parameter. -/
lemma inner_neuronEmb (ρ : OrthRep G d) (i : Fin m) (g : Trip d) (k : Param G m) :
    inner ℝ (neuronEmb ρ i g) k
      = ∑ a, coef ρ g.1 a * u k i a + ∑ b, coef ρ g.2.1 b * v k i b
        + ∑ c, coef ρ g.2.2 c * w k i c := by
  rw [inner_param_eq, Finset.sum_eq_single i]
  · simp only [u_neuronEmb_self, v_neuronEmb_self, w_neuronEmb_self]
  · intro j _ hj
    simp [u_neuronEmb_ne ρ hj, v_neuronEmb_ne ρ hj, w_neuronEmb_ne ρ hj]
  · simp

/-- `Σ_g u_X(g) f(g) = ⟨X, Σ_g f(g) ρ(g)⟩_F`. -/
lemma sum_coef_mul_eq_frobG (ρ : OrthRep G d) (X : Mat d) (f : G → ℝ) :
    ∑ g, coef ρ X g * f g = frobG X (∑ g, f g • mat ρ g) := by
  rw [frobG_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [frobG_smul, coef, mul_comm]

/-- The two Frobenius products of `General/` agree. (Used in the proof of `prop:Hgen` ("Hessian
spectrum").) -/
lemma frobG_eq_frobInner (X Y : Mat d) : frobG X Y = frobInner X Y := rfl

/-- (R2): the embedding scales the Frobenius inner product by `n/d`, and distinct neurons are
orthogonal: `⟪E_i g, E_j h⟫ = δ_{ij} (n/d) ⟪g, h⟫_F`. -/
lemma inner_neuronEmb_neuronEmb {ρ : OrthRep G d} (hS : SchurOrthogonal ρ) (i j : Fin m)
    (g h : Trip d) :
    inner ℝ (neuronEmb ρ i g) (neuronEmb ρ j h)
      = if i = j then ((Fintype.card G : ℝ) / d) * inner3 g h else 0 := by
  rw [inner_neuronEmb]
  split_ifs with hij
  · subst hij
    simp only [u_neuronEmb_self, v_neuronEmb_self, w_neuronEmb_self, hS.sum_coef_mul,
      inner3_apply, frobG_eq_frobInner]
    ring
  · have hji : i ≠ j := hij
    simp [u_neuronEmb_ne ρ hji, v_neuronEmb_ne ρ hji, w_neuronEmb_ne ρ hji]

/-- `E_i` is injective (by (R2)). (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma neuronEmb_injective {ρ : OrthRep G d} (hS : SchurOrthogonal ρ) (hd : 0 < d) (i : Fin m) :
    Function.Injective (neuronEmb ρ i) := by
  refine (injective_iff_map_eq_zero _).2 fun g hg ↦ ?_
  have := inner_neuronEmb_neuronEmb (m := m) hS i i g g
  rw [hg, inner_zero_left] at this
  simp only [↓reduceIte] at this
  have hn : (0 : ℝ) < (Fintype.card G : ℝ) / d := by
    have : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  exact inner3_self_eq_zero ((mul_eq_zero.1 this.symm).resolve_left hn.ne')

/-! ## Projection onto the `V_{[ρ]}³` blocks -/

/-- Additivity of the `u`-slot. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma u_add' (h h' : Param G m) (i : Fin m) (a : G) : u (h + h') i a = u h i a + u h' i a := rfl
/-- Additivity of the `v`-slot. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma v_add' (h h' : Param G m) (i : Fin m) (a : G) : v (h + h') i a = v h i a + v h' i a := rfl
/-- Additivity of the `w`-slot. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma w_add' (h h' : Param G m) (i : Fin m) (a : G) : w (h + h') i a = w h i a + w h' i a := rfl
/-- Homogeneity of the `u`-slot. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma u_smul' (c : ℝ) (h : Param G m) (i : Fin m) (a : G) : u (c • h) i a = c * u h i a := rfl
/-- Homogeneity of the `v`-slot. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma v_smul' (c : ℝ) (h : Param G m) (i : Fin m) (a : G) : v (c • h) i a = c * v h i a := rfl
/-- Homogeneity of the `w`-slot. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma w_smul' (c : ℝ) (h : Param G m) (i : Fin m) (a : G) : w (c • h) i a = c * w h i a := rfl
/-- The `u`-slot of a difference. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma u_sub' (h h' : Param G m) (i : Fin m) (a : G) : u (h - h') i a = u h i a - u h' i a := rfl
/-- The `v`-slot of a difference. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma v_sub' (h h' : Param G m) (i : Fin m) (a : G) : v (h - h') i a = v h i a - v h' i a := rfl
/-- The `w`-slot of a difference. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma w_sub' (h h' : Param G m) (i : Fin m) (a : G) : w (h - h') i a = w h i a - w h' i a := rfl

/-- The `u`-slot of a finite sum. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma u_sum' {κ : Type*} (s : Finset κ) (h : κ → Param G m) (i : Fin m) (a : G) :
    u (∑ t ∈ s, h t) i a = ∑ t ∈ s, u (h t) i a := by
  simp [u]
/-- The `v`-slot of a finite sum. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma v_sum' {κ : Type*} (s : Finset κ) (h : κ → Param G m) (i : Fin m) (a : G) :
    v (∑ t ∈ s, h t) i a = ∑ t ∈ s, v (h t) i a := by
  simp [v]
/-- The `w`-slot of a finite sum. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma w_sum' {κ : Type*} (s : Finset κ) (h : κ → Param G m) (i : Fin m) (a : G) :
    w (∑ t ∈ s, h t) i a = ∑ t ∈ s, w (h t) i a := by
  simp [w]

/-- The `V_{[ρ]}`-coordinate of a function: `f ↦ (d/n) Σ_g f(g) ρ(g)`, so that `u_{vrhoMat f}` is
the orthogonal projection of `f` onto `V_{[ρ]}` (by (R2)). -/
def vrhoMat (ρ : OrthRep G d) (f : G → ℝ) : Mat d :=
  ((d : ℝ) / Fintype.card G) • ∑ g, f g • mat ρ g

/-- `vrhoMat (u_X) = X` (by (R2)). (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma vrhoMat_coef {ρ : OrthRep G d} (hS : SchurOrthogonal ρ) (hd : 0 < d) (X : Mat d) :
    vrhoMat ρ (coef ρ X) = X := by
  have hn : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [vrhoMat, hS.sum_coef_smul, smul_smul,
    show (d : ℝ) / Fintype.card G * (Fintype.card G / d) = 1 by field_simp, one_smul]

/-- `vrhoMat 0 = 0`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma vrhoMat_zero (ρ : OrthRep G d) : vrhoMat ρ (fun _ ↦ 0) = 0 := by simp [vrhoMat]

/-- The `V_{[ρ]}³`-block of neuron `i` of a parameter, in matrix coordinates. -/
def blockProj (ρ : OrthRep G d) (i : Fin m) : Param G m →ₗ[ℝ] Trip d where
  toFun h := (vrhoMat ρ (u h i), vrhoMat ρ (v h i), vrhoMat ρ (w h i))
  map_add' h k := by
    simp only [vrhoMat, u_add', v_add', w_add', add_smul, Finset.sum_add_distrib, smul_add,
      Prod.mk_add_mk]
  map_smul' c h := by
    simp only [vrhoMat, u_smul', v_smul', w_smul', mul_smul, RingHom.id_apply, Prod.smul_mk,
      Finset.smul_sum]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;>
      exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

/-- `π_j E_i g = δ_{ij} g` (by (R2)). (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma blockProj_neuronEmb {ρ : OrthRep G d} (hS : SchurOrthogonal ρ) (hd : 0 < d) (i j : Fin m)
    (g : Trip d) : blockProj ρ j (neuronEmb ρ i g) = if j = i then g else 0 := by
  split_ifs with hji
  · subst hji
    simp only [blockProj, LinearMap.coe_mk, AddHom.coe_mk, u_neuronEmb_self, v_neuronEmb_self,
      w_neuronEmb_self, vrhoMat_coef hS hd]
  · simp only [blockProj, LinearMap.coe_mk, AddHom.coe_mk, u_neuronEmb_ne ρ hji,
      v_neuronEmb_ne ρ hji, w_neuronEmb_ne ρ hji]
    simp [vrhoMat]

/-- `⟪E_i g, h⟫ = (n/d) ⟪g, π_i h⟫_F` for every parameter `h`. -/
lemma inner_neuronEmb_eq (ρ : OrthRep G d) (hd : 0 < d) (i : Fin m) (g : Trip d)
    (h : Param G m) :
    inner ℝ (neuronEmb ρ i g) h = ((Fintype.card G : ℝ) / d) * inner3 g (blockProj ρ i h) := by
  have hn : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [inner_neuronEmb, sum_coef_mul_eq_frobG, sum_coef_mul_eq_frobG, sum_coef_mul_eq_frobG]
  simp only [blockProj, LinearMap.coe_mk, AddHom.coe_mk, inner3_apply, vrhoMat, ←
    frobG_eq_frobInner, frobG_smul]
  field_simp

/-- The part of a parameter orthogonal to all the blocks `E_i(M_d(ℝ)³)`:
`h − Σ_i E_i(π_i h)`. -/
def blockPerp (ρ : OrthRep G d) : Param G m →ₗ[ℝ] Param G m :=
  LinearMap.id - ∑ i, (neuronEmb ρ i).comp (blockProj ρ i)

/-- Unfolding `blockPerp`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma blockPerp_apply (ρ : OrthRep G d) (h : Param G m) :
    blockPerp ρ h = h - ∑ i, neuronEmb ρ i (blockProj ρ i h) := by
  simp [blockPerp, LinearMap.sum_apply]

/-- `h = Σ_i E_i π_i h + blockPerp h`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma eq_sum_add_perpPart (ρ : OrthRep G d) (h : Param G m) :
    h = ∑ i, neuronEmb ρ i (blockProj ρ i h) + blockPerp ρ h := by
  rw [blockPerp_apply]; abel

/-- `π_j (Σ_i E_i g_i) = g_j`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma blockProj_sum_neuronEmb {ρ : OrthRep G d} (hS : SchurOrthogonal ρ) (hd : 0 < d) (j : Fin m)
    (g : Fin m → Trip d) : blockProj ρ j (∑ i, neuronEmb ρ i (g i)) = g j := by
  rw [map_sum, Finset.sum_eq_single j]
  · simp [blockProj_neuronEmb hS hd]
  · intro i _ hij; simp [blockProj_neuronEmb hS hd, Ne.symm hij]
  · simp

/-- `π_j (blockPerp h) = 0`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma blockProj_perpPart {ρ : OrthRep G d} (hS : SchurOrthogonal ρ) (hd : 0 < d) (j : Fin m)
    (h : Param G m) : blockProj ρ j (blockPerp ρ h) = 0 := by
  rw [blockPerp_apply, map_sub, blockProj_sum_neuronEmb hS hd, sub_self]

/-- `blockPerp (E_i g) = 0`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma blockPerp_neuronEmb {ρ : OrthRep G d} (hS : SchurOrthogonal ρ) (hd : 0 < d) (i : Fin m)
    (g : Trip d) : blockPerp ρ (neuronEmb ρ i g) = 0 := by
  rw [blockPerp_apply, Finset.sum_eq_single i]
  · simp [blockProj_neuronEmb hS hd]
  · intro j _ hji; simp [blockProj_neuronEmb hS hd, hji]
  · simp

/-- The blocks are orthogonal to `blockPerp h`. (Used in the proof of `prop:Hgen` ("Hessian
spectrum").) -/
lemma inner_neuronEmb_perpPart {ρ : OrthRep G d} (hS : SchurOrthogonal ρ) (hd : 0 < d)
    (i : Fin m) (g : Trip d) (h : Param G m) :
    inner ℝ (neuronEmb ρ i g) (blockPerp ρ h) = 0 := by
  rw [inner_neuronEmb_eq ρ hd, blockProj_perpPart hS hd, map_zero, mul_zero]

/-- The slots of `blockPerp h` are orthogonal to `V_{[ρ]}` (the hypothesis of `cor:2I`). -/
lemma blockPerp_perp {ρ : OrthRep G d} (hS : SchurOrthogonal ρ) (hd : 0 < d) (h : Param G m)
    (i : Fin m) :
    PerpVrho ρ (u (blockPerp ρ h) i) ∧ PerpVrho ρ (v (blockPerp ρ h) i) ∧
      PerpVrho ρ (w (blockPerp ρ h) i) := by
  have hn : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have key : ∀ (f : G → ℝ), ∑ g, (f g - coef ρ (vrhoMat ρ f) g) • mat ρ g = 0 := by
    intro f
    simp only [sub_smul, Finset.sum_sub_distrib, hS.sum_coef_smul, vrhoMat, smul_smul]
    rw [show (Fintype.card G : ℝ) / d * (d / Fintype.card G) = 1 by field_simp, one_smul,
      sub_self]
  have hu : u (blockPerp ρ h) i = fun g ↦ u h i g - coef ρ (vrhoMat ρ (u h i)) g := by
    funext g
    rw [blockPerp_apply, u_sub', u_sum', Finset.sum_eq_single i]
    · simp [u_neuronEmb]; rfl
    · intro j _ hji; simp [u_neuronEmb, Ne.symm hji]
    · simp
  have hv : v (blockPerp ρ h) i = fun g ↦ v h i g - coef ρ (vrhoMat ρ (v h i)) g := by
    funext g
    rw [blockPerp_apply, v_sub', v_sum', Finset.sum_eq_single i]
    · simp [v_neuronEmb]; rfl
    · intro j _ hji; simp [v_neuronEmb, Ne.symm hji]
    · simp
  have hw : w (blockPerp ρ h) i = fun g ↦ w h i g - coef ρ (vrhoMat ρ (w h i)) g := by
    funext g
    rw [blockPerp_apply, w_sub', w_sum', Finset.sum_eq_single i]
    · simp [w_neuronEmb]; rfl
    · intro j _ hji; simp [w_neuronEmb, Ne.symm hji]
    · simp
  exact ⟨by rw [hu]; exact key _, by rw [hv]; exact key _, by rw [hw]; exact key _⟩

/-! ## Linearity of `lagHess` in its first argument -/

/-- `∇²f_θ[h, k]` is additive in `h`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma logitH_add_left (θ h h' k : Param G m) (a b c : G) :
    logitH θ (h + h') k a b c = logitH θ h k a b c + logitH θ h' k a b c := by
  simp only [logitH, u_add', v_add', w_add', ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `∇²f_θ[h, k]` is homogeneous in `h`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma logitH_smul_left (c' : ℝ) (θ h k : Param G m) (a b c : G) :
    logitH θ (c' • h) k a b c = c' * logitH θ h k a b c := by
  simp only [logitH, u_smul', v_smul', w_smul', Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `h ↦ hᵀ H(θ) k` as a linear functional. -/
def lagHessL (μ₀ : ℝ) (A : Finset ((G × G) × G)) (θ k : Param G m) : Param G m →ₗ[ℝ] ℝ where
  toFun h := lagHess μ₀ A θ h k
  map_add' h h' := by
    simp only [lagHess, marginH, logitH_add_left, inner_add_left, add_sub_add_comm,
      Finset.sum_add_distrib]
    ring
  map_smul' c h := by
    simp only [lagHess, marginH, logitH_smul_left, real_inner_smul_left, ← mul_sub,
      ← Finset.mul_sum, RingHom.id_apply, smul_eq_mul]
    ring

/-- Unfolding `lagHessL`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma lagHessL_apply (μ₀ : ℝ) (A : Finset ((G × G) × G)) (θ h k : Param G m) :
    lagHessL μ₀ A θ k h = lagHess μ₀ A θ h k := rfl

/-! ## The configuration `θ(𝓕)` in matrix coordinates -/

section Config

variable {ρ : OrthRep G d} {ι : Type*} [Fintype ι] {κ : ℝ} {p r : ι → Fin d → ℝ}
  {q : ι → Fin d → Fin d → ℝ} {e : Fin m ≃ ι × Fin d}

/-- The unit-norm matrix triple `N_i = (p_j q_{j,s}ᵀ, q_{j,s} r_jᵀ, p_j r_jᵀ)` of neuron
`i = (j, s)` of `θ(𝓕)`; the neuron is `κ N_i` in matrix coordinates (`neuronEmb_config`). -/
def configN (p r : ι → Fin d → ℝ) (q : ι → Fin d → Fin d → ℝ) (e : Fin m ≃ ι × Fin d)
    (i : Fin m) : Trip d :=
  normingMap (p (e i).1) (q (e i).1 (e i).2) (r (e i).1)

/-- The neuron `θ_i` of `θ(𝓕)` is `κ N_i` in matrix coordinates. -/
lemma neuronEmb_config (i : Fin m) :
    neuronEmb ρ i (κ • configN p r q e i) = neuronPart (config ρ κ p r q e) i := by
  ext ⟨l, s, g⟩
  simp only [neuronEmb, neuronPart, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
  split_ifs with hl
  · subst hl
    fin_cases s
    · exact (congrFun (u_config_coef (ρ := ρ) (κ := κ) (p := p) (r := r) (q := q) (e := e) l)
        g).symm
    · exact (congrFun (v_config_coef (ρ := ρ) (κ := κ) (p := p) (r := r) (q := q) (e := e) l)
        g).symm
    · exact (congrFun (w_config_coef (ρ := ρ) (κ := κ) (p := p) (r := r) (q := q) (e := e) l)
        g).symm
  · rfl

/-- The frame vectors `p_j` are unit vectors. (Used in the proof of `prop:Hgen` ("Hessian
spectrum").) -/
lemma unit_p_dot (hF : BalancedRankOneFrame p r) (j : ι) : p j ⬝ᵥ p j = 1 := by
  rw [← sum_sq_eq_dotProduct]; exact hF.unit_p j

/-- The frame vectors `r_j` are unit vectors. (Used in the proof of `prop:Hgen` ("Hessian
spectrum").) -/
lemma unit_r_dot (hF : BalancedRankOneFrame p r) (j : ι) : r j ⬝ᵥ r j = 1 := by
  rw [← sum_sq_eq_dotProduct]; exact hF.unit_r j

/-- The hidden basis vectors `q_{j,s}` are unit vectors. (Used in the proof of `prop:Hgen` ("Hessian
spectrum").) -/
lemma unit_q_dot (hq : ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0) (j : ι)
    (s : Fin d) : q j s ⬝ᵥ q j s = 1 := by
  simpa [dotProduct] using hq j s s

/-- Pulling a constant out of a sum. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma sum_mul_const_mul (f g : G → ℝ) (c : ℝ) :
    ∑ b, f b * (c * g b) = c * ∑ b, g b * f b := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

variable [DecidableEq G] [Nontrivial G] [Nonempty ι]

/-- **`prop:Hgen`** ("Hessian spectrum"), the per-neuron block on the network. At `θ = θ(𝓕)`
(`def:config`, with `μ₀` and `𝒜 = 𝒜_S` of `thm:config`), for every neuron `i` and every
`h ∈ M_d(ℝ)³`, the vector `E_i h ∈ V_{[ρ]}³` of neuron `i` satisfies
`(E_i h)ᵀ H(θ) k = ⟪E_i (hessOp N_i h), k⟫` for **all** `k ∈ Θ`, i.e. `H(θ) E_i = E_i ∘ hessOp N_i`:
the block of `H` on neuron `i`'s `V_{[ρ]}³`, in matrix coordinates, is `hessOp N_i = 2I − 2 Adj`,
and `H` maps it into itself. Since `⟪E_i g, E_i h⟫ = (n/d) ⟪g, h⟫_F`
(`inner_neuronEmb_neuronEmb`), `√(d/n) E_i` is an isometry, so in orthonormal coordinates the
block is again `hessOp N_i`. -/
theorem lagHess_neuronEmb (hS : SchurOrthogonal ρ) (hinj : Function.Injective ρ) (hd : 0 < d)
    (hκ : κ ^ 3 = (d : ℝ) ^ 2 / (2 * Fintype.card ι * ((d : ℝ) - chiMax ρ))) (i : Fin m)
    (h : Trip d) (k : Param G m) :
    lagHess (mu0 ρ κ) (activeSet (Smax ρ)) (config ρ κ p r q e) (neuronEmb ρ i h) k
      = inner ℝ (neuronEmb ρ i (hessOp (configN p r q e i) h)) k := by
  set θ := config ρ κ p r q e with hθ
  have hκ0 := kappa_pos hinj hd hκ
  have hlt := chiMax_lt ρ hinj
  have hSc : (0 : ℝ) < (Smax ρ).card := by exact_mod_cast (Smax_nonempty ρ).card_pos
  have hn : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdc : (0 : ℝ) < (d : ℝ) - chiMax ρ := by linarith
  set lam : ℝ := (∑ g, nuS (Smax ρ) g * chi ρ g) / d with hlam
  have hN : ∑ g, nuS (Smax ρ) g • mat ρ g = lam • (1 : Matrix (Fin d) (Fin d) ℝ) :=
    hS.sum_classFun_smul (nuS (Smax ρ)) (nuS_conj (Smax_conj ρ))
  set Nκ : Trip d := κ • configN p r q e i with hNκ
  have hu : u θ i = coef ρ Nκ.1 := u_config_coef i
  have hv : v θ i = coef ρ Nκ.2.1 := v_config_coef i
  have hw : w θ i = coef ρ Nκ.2.2 := w_config_coef i
  -- the pairing `P(g) = ⟪E_i g, k⟫`
  set P : Trip d → ℝ := fun g ↦ inner ℝ (neuronEmb ρ i g) k with hP
  have hsum : ∑ x ∈ activeSet (Smax ρ), marginH θ (neuronEmb ρ i h) k x.1 x.2
      = 2 * (lam * ((Fintype.card G : ℝ) / d)) * P (adjOp Nκ h) := by
    rw [sum_activeSet_marginH, Finset.sum_eq_single i]
    · simp only [u_neuronEmb_self, v_neuronEmb_self, w_neuronEmb_self, hu, hv, hw]
      rw [trilin_eq_v (nuS _) (coef ρ h.1) (v k i) (coef ρ Nκ.2.2),
        trilin_eq_u (nuS _) (u k i) (coef ρ h.2.1) (coef ρ Nκ.2.2),
        trilin_eq_w (nuS _) (coef ρ Nκ.1) (coef ρ h.2.1) (w k i),
        trilin_eq_w (nuS _) (coef ρ h.1) (coef ρ Nκ.2.1) (w k i),
        trilin_eq_v (nuS _) (coef ρ Nκ.1) (v k i) (coef ρ h.2.2),
        trilin_eq_u (nuS _) (u k i) (coef ρ Nκ.2.1) (coef ρ h.2.2)]
      simp only [sum_ac_coef hS hN, sum_bc_coef hS hN, sum_ab_coef hS hN, sum_mul_const_mul, hP,
        inner_neuronEmb, adjOp_apply, coefM_add, add_mul, Finset.sum_add_distrib]
      ring
    · intro l _ hl
      simp only [u_neuronEmb_ne ρ hl, v_neuronEmb_ne ρ hl, w_neuronEmb_ne ρ hl]
      simp [trilin]
    · simp
  have hadj : adjOp Nκ h = κ • adjOp (configN p r q e i) h := adjOp_smul_left _ _ _
  have hPs : ∀ (c : ℝ) g, P (c • g) = c * P g := fun c g ↦ by
    simp only [hP, map_smul, real_inner_smul_left]
  have hPsub : ∀ g g', P (g - g') = P g - P g' := fun g g' ↦ by
    simp only [hP, map_sub, inner_sub_left]
  rw [lagHess, hsum, hadj, hPs]
  show 2 * P h - _ = P (hessOp (configN p r q e i) h)
  rw [hessOp_apply, hPsub, hPs, hPs, hlam, sum_nuS_chi, mu0, cchi]
  field_simp

end Config

/-! ## Consequences on the network -/

section Network

variable {ρ : OrthRep G d} {ι : Type*} [Fintype ι] {κ : ℝ} {p r : ι → Fin d → ℝ}
  {q : ι → Fin d → Fin d → ℝ} {e : Fin m ≃ ι × Fin d}
  [DecidableEq G] [Nontrivial G] [Nonempty ι]

/-- **`prop:Hgen`** ("Hessian spectrum"), eigenvectors on the network: if `g` is an eigenvector of
the block `hessOp N_i` with eigenvalue `μ`, then `E_i g` is an eigenvector of `H(θ(𝓕))` with
eigenvalue `μ`: `(E_i g)ᵀ H k = μ ⟪E_i g, k⟫` for all `k`. -/
theorem lagHess_neuronEmb_eigen (hS : SchurOrthogonal ρ) (hinj : Function.Injective ρ)
    (hd : 0 < d)
    (hκ : κ ^ 3 = (d : ℝ) ^ 2 / (2 * Fintype.card ι * ((d : ℝ) - chiMax ρ))) (i : Fin m)
    {μ : ℝ} {g : Trip d} (hg : g ∈ (hessOp (configN p r q e i)).eigenspace μ) (k : Param G m) :
    lagHess (mu0 ρ κ) (activeSet (Smax ρ)) (config ρ κ p r q e) (neuronEmb ρ i g) k
      = μ * inner ℝ (neuronEmb ρ i g) k := by
  rw [lagHess_neuronEmb hS hinj hd hκ, Module.End.mem_eigenspace_iff.1 hg, map_smul,
    real_inner_smul_left]

/-! ## `H(θ(𝓕))` as an operator -/

/-- The operator `Σ_i E_i ∘ hessOp N_i ∘ π_i + 2·(id − Σ_i E_i π_i)` on `Θ`; at `θ(𝓕)` with
`N_i = configN …` it represents the Hessian bilinear form `lagHess` (`lagHess_eq_inner_hessVec`). -/
def hessVec (ρ : OrthRep G d) (N : Fin m → Trip d) : Param G m →ₗ[ℝ] Param G m :=
  ∑ i, (neuronEmb ρ i).comp ((hessOp (N i)).comp (blockProj ρ i)) + (2 : ℝ) • blockPerp ρ

/-- Unfolding `hessVec`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma hessVec_apply (ρ : OrthRep G d) (N : Fin m → Trip d) (h : Param G m) :
    hessVec ρ N h
      = ∑ i, neuronEmb ρ i (hessOp (N i) (blockProj ρ i h)) + (2 : ℝ) • blockPerp ρ h := by
  simp [hessVec, LinearMap.sum_apply]

/-- `hessVec ∘ E_i = E_i ∘ hessOp N_i`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma hessVec_neuronEmb (hS : SchurOrthogonal ρ) (hd : 0 < d) (N : Fin m → Trip d) (i : Fin m)
    (g : Trip d) : hessVec ρ N (neuronEmb ρ i g) = neuronEmb ρ i (hessOp (N i) g) := by
  rw [hessVec_apply, blockPerp_neuronEmb hS hd, smul_zero, add_zero, Finset.sum_eq_single i]
  · simp [blockProj_neuronEmb hS hd]
  · intro j _ hji; simp [blockProj_neuronEmb hS hd, hji]
  · simp

/-- `blockPerp` is idempotent. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma blockPerp_perpPart (hS : SchurOrthogonal ρ) (hd : 0 < d) (h : Param G m) :
    blockPerp ρ (blockPerp ρ h) = blockPerp ρ h := by
  rw [blockPerp_apply ρ (blockPerp ρ h)]
  simp [blockProj_perpPart hS hd]

/-- `π_j ∘ hessVec = hessOp N_j ∘ π_j`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma blockProj_hessVec (hS : SchurOrthogonal ρ) (hd : 0 < d) (N : Fin m → Trip d) (j : Fin m)
    (h : Param G m) : blockProj ρ j (hessVec ρ N h) = hessOp (N j) (blockProj ρ j h) := by
  rw [hessVec_apply, map_add, blockProj_sum_neuronEmb hS hd, map_smul, blockProj_perpPart hS hd,
    smul_zero, add_zero]

/-- `blockPerp ∘ hessVec = 2 blockPerp`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma blockPerp_hessVec (hS : SchurOrthogonal ρ) (hd : 0 < d) (N : Fin m → Trip d)
    (h : Param G m) : blockPerp ρ (hessVec ρ N h) = (2 : ℝ) • blockPerp ρ h := by
  rw [hessVec_apply, map_add, map_sum, map_smul, blockPerp_perpPart hS hd]
  simp [blockPerp_neuronEmb hS hd]

/-- **`prop:Hgen`** ("Hessian spectrum") and **`cor:2I`** ("H = 2I off the chosen
representation"), assembled: at `θ = θ(𝓕)`, `hᵀ H(θ) k = ⟪hessVec h, k⟫` for all `h, k`, where
`hessVec = Σ_i E_i ∘ hessOp N_i ∘ π_i + 2(id − Σ_i E_i π_i)`. So `H(θ)` is block diagonal over the
neurons, is `2I` on the complement of the blocks `V_{[ρ]}³`, and on the block of neuron `i`, in
matrix coordinates, is `hessOp N_i = 2I − 2 Adj`. -/
theorem lagHess_eq_inner_hessVec (hS : SchurOrthogonal ρ) (hinj : Function.Injective ρ)
    (hd : 0 < d) (hκ : κ ^ 3 = (d : ℝ) ^ 2 / (2 * Fintype.card ι * ((d : ℝ) - chiMax ρ)))
    (h k : Param G m) :
    lagHess (mu0 ρ κ) (activeSet (Smax ρ)) (config ρ κ p r q e) h k
      = inner ℝ (hessVec ρ (configN p r q e) h) k := by
  have hθ : ∀ i, InVrho ρ (u (config ρ κ p r q e) i) ∧ InVrho ρ (v (config ρ κ p r q e) i) ∧
      InVrho ρ (w (config ρ κ p r q e) i) :=
    fun i ↦ ⟨⟨_, u_config_coef i⟩, ⟨_, v_config_coef i⟩, ⟨_, w_config_coef i⟩⟩
  conv_lhs => rw [eq_sum_add_perpPart ρ h]
  rw [← lagHessL_apply, map_add, map_sum]
  simp only [lagHessL_apply, lagHess_neuronEmb hS hinj hd hκ]
  rw [cor_2I_hess hS (Smax ρ) (Smax_conj ρ) _ hθ (blockPerp_perp hS hd h) k, hessVec_apply,
    inner_add_left, sum_inner, real_inner_smul_left]

/-- **`prop:Hgen`** ("Hessian spectrum"), the per-neuron spectrum on the network: the
`μ`-eigenvectors of `H(θ(𝓕))` lying in the block `E_i(M_d(ℝ)³) = V_{[ρ]}³` of neuron `i` are exactly
the images of the `μ`-eigenvectors of `hessOp N_i`; hence (with `hessOp_spectrum`) the block has
eigenvalues `−2, 0, 4, 2` with multiplicities `1, 3(d−1), 3d−1, 3(d−1)²` and no others. -/
theorem eigenspace_hessVec_block (hS : SchurOrthogonal ρ) (hd : 0 < d) (N : Fin m → Trip d)
    (i : Fin m) (μ : ℝ) :
    Module.End.eigenspace (hessVec ρ N) μ ⊓ LinearMap.range (neuronEmb ρ i)
      = ((hessOp (N i)).eigenspace μ).map (neuronEmb ρ i) := by
  ext x
  simp only [Submodule.mem_inf, LinearMap.mem_range, Submodule.mem_map,
    Module.End.mem_eigenspace_iff]
  constructor
  · rintro ⟨hx, g, rfl⟩
    refine ⟨g, neuronEmb_injective hS hd i ?_, rfl⟩
    rw [← hessVec_neuronEmb hS hd, hx, map_smul]
  · rintro ⟨g, hg, rfl⟩
    exact ⟨by rw [hessVec_neuronEmb hS hd, hg, map_smul], g, rfl⟩

/-- **`prop:Hgen`** ("Hessian spectrum"): the multiplicities of the per-neuron block on the network
equal those of `hessOp N_i`. -/
theorem finrank_eigenspace_hessVec_block (hS : SchurOrthogonal ρ) (hd : 0 < d)
    (N : Fin m → Trip d) (i : Fin m) (μ : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace (hessVec ρ N) μ ⊓ LinearMap.range (neuronEmb ρ i) :
      Submodule ℝ (Param G m)) = Module.finrank ℝ ((hessOp (N i)).eigenspace μ) := by
  rw [eigenspace_hessVec_block hS hd]
  exact (Submodule.equivMapOfInjective _ (neuronEmb_injective hS hd i) _).finrank_eq.symm

/-- **`prop:Hgen`** ("Hessian spectrum"), full per-neuron statement at `θ(𝓕)`. For every neuron
`i = (j, s)` with `N_i = (p_j q_{j,s}ᵀ, q_{j,s} r_jᵀ, p_j r_jᵀ)`, in the block
`B_i = E_i(M_d(ℝ)³) = V_{[ρ]}³` of neuron `i` (of dimension `3d²`), the operator `hessVec`
representing `H(θ)` has
* `μ = −2` with multiplicity `1`, eigenvector the neuron `θ_i = E_i(κ N_i)` itself;
* `μ = 0` with multiplicity `3(d−1)`, eigenvectors `E_i(gaugeSpace)`;
* `μ = 4` with multiplicity `3d − 1`;
* `μ = 2` with multiplicity `3(d−1)²`;
* no other eigenvalue on `B_i`. -/
theorem prop_Hgen_block (hS : SchurOrthogonal ρ) (hinj : Function.Injective ρ) (hd : 0 < d)
    (hF : BalancedRankOneFrame p r)
    (hq : ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0)
    (hκ : κ ^ 3 = (d : ℝ) ^ 2 / (2 * Fintype.card ι * ((d : ℝ) - chiMax ρ))) (i : Fin m) :
    (∀ h k, lagHess (mu0 ρ κ) (activeSet (Smax ρ)) (config ρ κ p r q e) h k
      = inner ℝ (hessVec ρ (configN p r q e) h) k) ∧
    Module.finrank ℝ (LinearMap.range (neuronEmb (m := m) ρ i)) = 3 * d ^ 2 ∧
    hessVec ρ (configN p r q e) (neuronPart (config ρ κ p r q e) i)
      = (-2 : ℝ) • neuronPart (config ρ κ p r q e) i ∧
    Module.finrank ℝ (Module.End.eigenspace (hessVec ρ (configN p r q e)) (-2)
      ⊓ LinearMap.range (neuronEmb ρ i) : Submodule ℝ (Param G m)) = 1 ∧
    Module.End.eigenspace (hessVec ρ (configN p r q e)) 0 ⊓ LinearMap.range (neuronEmb ρ i)
      = (gaugeSpace (p (e i).1) (q (e i).1 (e i).2) (r (e i).1)).map (neuronEmb ρ i) ∧
    Module.finrank ℝ (Module.End.eigenspace (hessVec ρ (configN p r q e)) 0
      ⊓ LinearMap.range (neuronEmb ρ i) : Submodule ℝ (Param G m)) = 3 * (d - 1) ∧
    Module.finrank ℝ (Module.End.eigenspace (hessVec ρ (configN p r q e)) 4
      ⊓ LinearMap.range (neuronEmb ρ i) : Submodule ℝ (Param G m)) = 3 * d - 1 ∧
    Module.finrank ℝ (Module.End.eigenspace (hessVec ρ (configN p r q e)) 2
      ⊓ LinearMap.range (neuronEmb ρ i) : Submodule ℝ (Param G m)) = 3 * (d - 1) ^ 2 ∧
    (∀ μ : ℝ, μ ≠ -2 → μ ≠ 0 → μ ≠ 4 → μ ≠ 2 →
      Module.End.eigenspace (hessVec ρ (configN p r q e)) μ ⊓ LinearMap.range (neuronEmb ρ i)
        = ⊥) := by
  have hp := unit_p_dot hF (e i).1
  have hr := unit_r_dot hF (e i).1
  have hq' := unit_q_dot hq (e i).1 (e i).2
  obtain ⟨s1, s2, s3, s4, s5, f1, f2, f3, f4⟩ := hessOp_spectrum hp hq' hr
  refine ⟨lagHess_eq_inner_hessVec hS hinj hd hκ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj (neuronEmb_injective hS hd i), finrank_trip]
  · rw [← neuronEmb_config, hessVec_neuronEmb hS hd, map_smul, configN,
      hessOp_normingMap hp hq' hr, smul_comm, map_smul]
  · rw [finrank_eigenspace_hessVec_block hS hd]; simp only [configN]
    exact (congrArg (fun U : Submodule ℝ (Trip d) ↦ Module.finrank ℝ U) s1).trans f1
  · rw [eigenspace_hessVec_block hS hd]; simp only [configN]; rw [s2]
  · rw [finrank_eigenspace_hessVec_block hS hd]; simp only [configN]
    exact (congrArg (fun U : Submodule ℝ (Trip d) ↦ Module.finrank ℝ U) s2).trans f2
  · rw [finrank_eigenspace_hessVec_block hS hd]; simp only [configN]
    exact (congrArg (fun U : Submodule ℝ (Trip d) ↦ Module.finrank ℝ U) s3).trans f3
  · rw [finrank_eigenspace_hessVec_block hS hd]; simp only [configN]
    exact (congrArg (fun U : Submodule ℝ (Trip d) ↦ Module.finrank ℝ U) s4).trans f4
  · intro μ m1 m2 m3 m4
    rw [eigenspace_hessVec_block hS hd]; simp only [configN]; rw [s5 μ m1 m2 m3 m4,
      Submodule.map_bot]

/-! ## The danger space and `H ≥ 2` off it -/

/-- The per-neuron danger space `ℝ N_i ⊕ gauge_i` in matrix coordinates
(`= Nuclear.dangerAt (κ N_i)`
as a set, `dangerAt_eq_sup`). -/
def neuronDanger (p r : ι → Fin d → ℝ) (q : ι → Fin d → Fin d → ℝ) (e : Fin m ≃ ι × Fin d)
    (i : Fin m) : Submodule ℝ (Trip d) :=
  scalSpace (p (e i).1) (q (e i).1 (e i).2) (r (e i).1)
    ⊔ gaugeSpace (p (e i).1) (q (e i).1 (e i).2) (r (e i).1)

/-- `(g_i)_i ↦ Σ_i E_i g_i` on `Π_i (ℝ N_i ⊕ gauge_i)`. -/
def dangerMap (ρ : OrthRep G d) (p r : ι → Fin d → ℝ) (q : ι → Fin d → Fin d → ℝ)
    (e : Fin m ≃ ι × Fin d) : ((i : Fin m) → neuronDanger p r q e i) →ₗ[ℝ] Param G m :=
  ∑ i, (neuronEmb ρ i).comp ((neuronDanger p r q e i).subtype.comp (LinearMap.proj i))

/-- **The danger space** `D = ⊕_i (ℝθ_i ⊕ gauge_i)` of `prop:Hgen`. -/
def dangerSpace (ρ : OrthRep G d) (p r : ι → Fin d → ℝ) (q : ι → Fin d → Fin d → ℝ)
    (e : Fin m ≃ ι × Fin d) : Submodule ℝ (Param G m) :=
  LinearMap.range (dangerMap ρ p r q e)

/-- Unfolding `dangerMap`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma dangerMap_apply (g : (i : Fin m) → neuronDanger p r q e i) :
    dangerMap ρ p r q e g = ∑ i, neuronEmb ρ i (g i) := by
  simp [dangerMap, LinearMap.sum_apply]

/-- `E_i(ℝ N_i ⊕ gauge_i) ⊆ D`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma neuronEmb_mem_dangerSpace (i : Fin m) {g : Trip d} (hg : g ∈ neuronDanger p r q e i) :
    neuronEmb ρ i g ∈ dangerSpace ρ p r q e := by
  refine ⟨Pi.single i ⟨g, hg⟩, ?_⟩
  rw [dangerMap_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · simp

/-- **`prop:Hgen`** ("Hessian spectrum") / **`prop:nuclear`** ("Nuclear decompositions"):
`D = {Σ_i E_i g_i : g_i ∈ Nuclear.dangerAt (κ N_i)}`; each `Nuclear.dangerAt (κ N_i)` is the
tangent space of the norming set at `N_i` plus the scaling (`Nuclear.dangerAt_eq`). -/
theorem mem_dangerSpace_iff (hF : BalancedRankOneFrame p r)
    (hq : ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0) (hκ0 : κ ≠ 0)
    (x : Param G m) :
    x ∈ dangerSpace ρ p r q e ↔ ∃ g : Fin m → Trip d,
      (∀ i, g i ∈ Nuclear.dangerAt (κ • configN p r q e i)) ∧ x = ∑ i, neuronEmb ρ i (g i) := by
  have hD : ∀ i, (Nuclear.dangerAt (κ • configN p r q e i) : Set (Trip d))
      = (neuronDanger p r q e i : Set (Trip d)) := fun i ↦
    dangerAt_eq_sup hκ0 (unit_p_dot hF _) (unit_q_dot hq _ _) (unit_r_dot hF _)
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨fun i ↦ g i, fun i ↦ ?_, dangerMap_apply g⟩
    have := (g i).2; rw [← SetLike.mem_coe, ← hD i] at this; exact this
  · rintro ⟨g, hg, rfl⟩
    have hg' : ∀ i, g i ∈ neuronDanger p r q e i := fun i ↦ by
      have := hg i; rw [← SetLike.mem_coe, ← hD i]; exact this
    exact ⟨fun i ↦ ⟨g i, hg' i⟩, by rw [dangerMap_apply]⟩

/-- The parametrisation of `D` is injective. (Used in the proof of `prop:Hgen` ("Hessian
spectrum").) -/
lemma dangerMap_injective (hS : SchurOrthogonal ρ) (hd : 0 < d) :
    Function.Injective (dangerMap ρ p r q e) := by
  refine (injective_iff_map_eq_zero _).2 fun g hg ↦ funext fun j ↦ Subtype.ext ?_
  have := congrArg (blockProj ρ j) hg
  rw [dangerMap_apply, blockProj_sum_neuronEmb hS hd, map_zero] at this
  exact this

/-- **`prop:Hgen`** ("Hessian spectrum"): `dim D = ℓ d (3d − 2)`. -/
theorem finrank_dangerSpace_config (hS : SchurOrthogonal ρ) (hd : 0 < d)
    (hF : BalancedRankOneFrame p r)
    (hq : ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0) :
    Module.finrank ℝ (dangerSpace ρ p r q e) = Fintype.card ι * d * (3 * d - 2) := by
  rw [dangerSpace, LinearMap.finrank_range_of_inj (dangerMap_injective hS hd),
    Module.finrank_pi_fintype]
  have : ∀ i, Module.finrank ℝ (neuronDanger p r q e i) = 3 * d - 2 := fun i ↦
    finrank_dangerSpace (unit_p_dot hF _) (unit_q_dot hq _ _) (unit_r_dot hF _)
  simp only [this, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Fintype.card_fin, show m = Fintype.card (Fin m) from (Fintype.card_fin m).symm,
    Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]

/-- `⟪blockPerp h, h⟫ = ‖blockPerp h‖²`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma inner_perpPart_self_eq (hS : SchurOrthogonal ρ) (hd : 0 < d) (h : Param G m) :
    inner ℝ (blockPerp ρ h) h = inner ℝ (blockPerp ρ h) (blockPerp ρ h) := by
  nth_rewrite 2 [eq_sum_add_perpPart ρ h]
  rw [inner_add_right, inner_sum, Finset.sum_eq_zero, zero_add]
  intro i _
  rw [real_inner_comm, inner_neuronEmb_perpPart hS hd]

/-- `‖h‖² = (n/d) Σ_i ‖π_i h‖_F² + ‖blockPerp h‖²`. (Used in the proof of `prop:Hgen` ("Hessian
spectrum").) -/
lemma inner_self_decomp (hS : SchurOrthogonal ρ) (hd : 0 < d) (h : Param G m) :
    inner ℝ h h = ∑ i, ((Fintype.card G : ℝ) / d) * inner3 (blockProj ρ i h) (blockProj ρ i h)
      + inner ℝ (blockPerp ρ h) (blockPerp ρ h) := by
  nth_rewrite 1 [eq_sum_add_perpPart ρ h]
  rw [inner_add_left, sum_inner, inner_perpPart_self_eq hS hd]
  simp only [inner_neuronEmb_eq ρ hd]

/-- `hᵀ H h = (n/d) Σ_i ⟪hessOp N_i π_i h, π_i h⟫ + 2 ‖blockPerp h‖²`. (Used in the proof of
`prop:Hgen` ("Hessian spectrum").) -/
lemma lagHess_self_decomp (hS : SchurOrthogonal ρ) (hinj : Function.Injective ρ) (hd : 0 < d)
    (hκ : κ ^ 3 = (d : ℝ) ^ 2 / (2 * Fintype.card ι * ((d : ℝ) - chiMax ρ))) (h : Param G m) :
    lagHess (mu0 ρ κ) (activeSet (Smax ρ)) (config ρ κ p r q e) h h
      = ∑ i, ((Fintype.card G : ℝ) / d)
          * inner3 (hessOp (configN p r q e i) (blockProj ρ i h)) (blockProj ρ i h)
        + 2 * inner ℝ (blockPerp ρ h) (blockPerp ρ h) := by
  rw [lagHess_eq_inner_hessVec hS hinj hd hκ, hessVec_apply, inner_add_left, sum_inner,
    real_inner_smul_left, inner_perpPart_self_eq hS hd]
  simp only [inner_neuronEmb_eq ρ hd]

/-- **`prop:Hgen`** ("Hessian spectrum"): "`H ≥ 2` off the danger space": at `θ(𝓕)`, every
`h ⊥ D` satisfies `hᵀ H(θ) h ≥ 2 ‖h‖²`. -/
theorem lagHess_ge_two_of_perp_danger (hS : SchurOrthogonal ρ) (hinj : Function.Injective ρ)
    (hd : 0 < d) (hF : BalancedRankOneFrame p r)
    (hq : ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0)
    (hκ : κ ^ 3 = (d : ℝ) ^ 2 / (2 * Fintype.card ι * ((d : ℝ) - chiMax ρ))) {h : Param G m}
    (hh : ∀ x ∈ dangerSpace ρ p r q e, inner ℝ h x = 0) :
    2 * ‖h‖ ^ 2 ≤ lagHess (mu0 ρ κ) (activeSet (Smax ρ)) (config ρ κ p r q e) h h := by
  have hn : (0 : ℝ) < (Fintype.card G : ℝ) / d := by
    have : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  rw [← real_inner_self_eq_norm_sq, inner_self_decomp hS hd, lagHess_self_decomp hS hinj hd hκ,
    mul_add, Finset.mul_sum]
  have hblock : ∀ i, 2 * (((Fintype.card G : ℝ) / d) * inner3 (blockProj ρ i h) (blockProj ρ i h))
      ≤ ((Fintype.card G : ℝ) / d)
          * inner3 (hessOp (configN p r q e i) (blockProj ρ i h)) (blockProj ρ i h) := by
    intro i
    have horth : Orth3 (ℝ ∙ blockProj ρ i h) (neuronDanger p r q e i) := by
      intro x hx g hg
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      have := hh _ (neuronEmb_mem_dangerSpace i hg)
      rw [real_inner_comm, inner_neuronEmb_eq ρ hd] at this
      rw [map_smul, LinearMap.smul_apply, inner3_comm,
        (mul_eq_zero.1 this).resolve_left hn.ne', smul_zero]
    have := hessOp_ge_two (unit_p_dot hF (e i).1) (unit_q_dot hq (e i).1 (e i).2)
      (unit_r_dot hF (e i).1) horth
    rw [configN]; nlinarith
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hblock i
  linarith

/-! ## Mass transfers -/

/-- `ξ ↦ Σ_i ξ_i θ_i`. -/
def massMap (θ : Param G m) : (Fin m → ℝ) →ₗ[ℝ] Param G m where
  toFun ξ := ∑ i, ξ i • neuronPart θ i
  map_add' ξ ζ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c ξ := by simp [Finset.smul_sum, smul_smul]

/-- `ξ ↦ Σ_i ξ_i`. -/
def sumL (m : ℕ) : (Fin m → ℝ) →ₗ[ℝ] ℝ where
  toFun ξ := ∑ i, ξ i
  map_add' ξ ζ := by simp [Finset.sum_add_distrib]
  map_smul' c ξ := by simp [Finset.mul_sum]

/-- **The mass transfers** `{Σ_i ξ_i θ_i : Σ_i ξ_i = 0}` of `prop:Hgen`. -/
def massSpace (θ : Param G m) : Submodule ℝ (Param G m) :=
  (LinearMap.ker (sumL m)).map (massMap θ)

/-- Unfolding `massMap`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma massMap_apply (θ : Param G m) (ξ : Fin m → ℝ) : massMap θ ξ = ∑ i, ξ i • neuronPart θ i :=
  rfl

/-- `θ = Σ_i θ_i`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma sum_neuronPart (θ : Param G m) : ∑ i, neuronPart θ i = θ := by
  ext ⟨l, s, g⟩
  simp only [neuronPart, WithLp.ofLp_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single l] <;> simp_all

/-- `‖N‖² = 3`. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma inner3_normingMap_self {p q r : Vec d} (hp : p ⬝ᵥ p = 1) (hq : q ⬝ᵥ q = 1)
    (hr : r ⬝ᵥ r = 1) : inner3 (normingMap p q r) (normingMap p q r) = 3 := by
  simp only [inner3_apply, normingMap, Nuclear.frobInner_vecMulVec, hp, hq, hr]; norm_num

/-- `⟪θ_i, θ_j⟫ = δ_{ij} 3 (n/d) κ²`: distinct neurons are orthogonal and all have the same norm.
(Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma inner_neuronPart_neuronPart (hS : SchurOrthogonal ρ) (hF : BalancedRankOneFrame p r)
    (hq : ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0) (i j : Fin m) :
    inner ℝ (neuronPart (config ρ κ p r q e) i) (neuronPart (config ρ κ p r q e) j)
      = if i = j then 3 * ((Fintype.card G : ℝ) / d) * κ ^ 2 else 0 := by
  rw [← neuronEmb_config, ← neuronEmb_config, inner_neuronEmb_neuronEmb hS]
  split_ifs with hij
  · subst hij
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, configN,
      inner3_normingMap_self (unit_p_dot hF _) (unit_q_dot hq _ _) (unit_r_dot hF _)]
    ring
  · rfl

/-- **`prop:Hgen`** ("Hessian spectrum"): "`Σ_i ξ_i θ_i` is orthogonal to `θ` iff `Σ_i ξ_i = 0`
(all neurons have equal norm)": `⟪Σ_i ξ_i θ_i, θ⟫ = 3 (n/d) κ² Σ_i ξ_i`. -/
theorem inner_massMap_config (hS : SchurOrthogonal ρ) (hF : BalancedRankOneFrame p r)
    (hq : ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0) (ξ : Fin m → ℝ) :
    inner ℝ (massMap (config ρ κ p r q e) ξ) (config ρ κ p r q e)
      = 3 * ((Fintype.card G : ℝ) / d) * κ ^ 2 * ∑ i, ξ i := by
  have hθ : inner ℝ (massMap (config ρ κ p r q e) ξ) (config ρ κ p r q e)
      = inner ℝ (massMap (config ρ κ p r q e) ξ) (∑ i, neuronPart (config ρ κ p r q e) i) := by
    rw [sum_neuronPart]
  rw [hθ, massMap_apply, sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, inner_sum, Finset.sum_eq_single i]
  · simp only [inner_neuronPart_neuronPart hS hF hq, ↓reduceIte]; ring
  · intro j _ hji; simp [inner_neuronPart_neuronPart hS hF hq, Ne.symm hji]
  · simp

/-- **`prop:Hgen`** ("Hessian spectrum"): the mass transfers are `−2`-eigenvectors of `H(θ(𝓕))`
(linear combinations of the scalings `θ_i`, `hess_neuron_config`). -/
theorem lagHess_massMap (hS : SchurOrthogonal ρ) (hinj : Function.Injective ρ) (hd : 0 < d)
    (hF : BalancedRankOneFrame p r)
    (hq : ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0)
    (hκ : κ ^ 3 = (d : ℝ) ^ 2 / (2 * Fintype.card ι * ((d : ℝ) - chiMax ρ))) (ξ : Fin m → ℝ)
    (k : Param G m) :
    lagHess (mu0 ρ κ) (activeSet (Smax ρ)) (config ρ κ p r q e) (massMap (config ρ κ p r q e) ξ) k
      = -2 * inner ℝ (massMap (config ρ κ p r q e) ξ) k := by
  rw [← lagHessL_apply, massMap_apply, map_sum, sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, lagHessL_apply, hess_neuron_config hS hinj hd hF hq hκ,
    real_inner_smul_left]
  ring

/-- **`prop:Hgen`** ("Hessian spectrum"): the mass transfers (indeed all `Σ ξ_i θ_i`) are orthogonal
to the gauge directions `E_j(gauge_j)` of every neuron. -/
theorem inner_massMap_gauge (hS : SchurOrthogonal ρ) (hF : BalancedRankOneFrame p r)
    (hq : ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0) (ξ : Fin m → ℝ)
    (j : Fin m) {g : Trip d}
    (hg : g ∈ gaugeSpace (p (e j).1) (q (e j).1 (e j).2) (r (e j).1)) :
    inner ℝ (massMap (config ρ κ p r q e) ξ) (neuronEmb ρ j g) = 0 := by
  rw [massMap_apply, sum_inner]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [real_inner_smul_left, ← neuronEmb_config, inner_neuronEmb_neuronEmb hS]
  split_ifs with hij
  · subst hij
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, configN,
      orth_scal_gauge (unit_p_dot hF _) (unit_q_dot hq _ _) (unit_r_dot hF _) _
        (Submodule.mem_span_singleton_self _) g hg]
    ring
  · ring

/-- `ξ ↦ Σ_i ξ_i θ_i` is injective. (Used in the proof of `prop:Hgen` ("Hessian spectrum").) -/
lemma massMap_injective (hS : SchurOrthogonal ρ) (hinj : Function.Injective ρ) (hd : 0 < d)
    (hF : BalancedRankOneFrame p r)
    (hq : ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0)
    (hκ : κ ^ 3 = (d : ℝ) ^ 2 / (2 * Fintype.card ι * ((d : ℝ) - chiMax ρ))) :
    Function.Injective (massMap (config ρ κ p r q e)) := by
  have hκ0 := kappa_pos hinj hd hκ
  have hn : (0 : ℝ) < (Fintype.card G : ℝ) / d := by
    have : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  refine (injective_iff_map_eq_zero _).2 fun ξ hξ ↦ funext fun j ↦ ?_
  have := congrArg (fun x ↦ inner ℝ x (neuronPart (config ρ κ p r q e) j)) hξ
  simp only [massMap_apply, sum_inner, real_inner_smul_left, inner_neuronPart_neuronPart hS hF hq,
    inner_zero_left, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
  have h3 : 3 * ((Fintype.card G : ℝ) / d) * κ ^ 2 ≠ 0 := by positivity
  exact (mul_eq_zero.1 this).resolve_right h3

/-- **`prop:Hgen`** ("Hessian spectrum"): there are `ℓd − 1` independent mass transfers. -/
theorem finrank_massSpace (hS : SchurOrthogonal ρ) (hinj : Function.Injective ρ) (hd : 0 < d)
    (hF : BalancedRankOneFrame p r)
    (hq : ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0)
    (hκ : κ ^ 3 = (d : ℝ) ^ 2 / (2 * Fintype.card ι * ((d : ℝ) - chiMax ρ))) :
    Module.finrank ℝ (massSpace (config ρ κ p r q e)) = Fintype.card ι * d - 1 := by
  have hm : m = Fintype.card ι * d := by
    rw [show m = Fintype.card (Fin m) from (Fintype.card_fin m).symm, Fintype.card_congr e,
      Fintype.card_prod, Fintype.card_fin]
  have hm1 : 0 < m := by rw [hm]; exact Nat.mul_pos Fintype.card_pos hd
  rw [massSpace, ← (Submodule.equivMapOfInjective _ (massMap_injective hS hinj hd hF hq hκ)
    _).finrank_eq]
  have h := LinearMap.finrank_range_add_finrank_ker (sumL m)
  have hr : LinearMap.range (sumL m) = ⊤ := LinearMap.range_eq_top.2 fun t ↦
    ⟨Pi.single ⟨0, hm1⟩ t, by simp [sumL]⟩
  rw [hr, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
  omega

/-- **`prop:Hgen`** ("Hessian spectrum"): the `−2`-eigenspace of `H(θ(𝓕))` is exactly the span of
the scalings `θ_i` (dimension `ℓd`); so, on the normal space `θ^⊥`, the negative directions of
`H` are the mass transfers: `{h ⊥ θ : H h = −2h} = massSpace`. -/
theorem eigenspace_neg_two_hessVec (hS : SchurOrthogonal ρ) (hinj : Function.Injective ρ)
    (hd : 0 < d) (hF : BalancedRankOneFrame p r)
    (hq : ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0)
    (hκ : κ ^ 3 = (d : ℝ) ^ 2 / (2 * Fintype.card ι * ((d : ℝ) - chiMax ρ))) :
    Module.End.eigenspace (hessVec ρ (configN p r q e)) (-2)
        = LinearMap.range (massMap (config ρ κ p r q e)) ∧
      (∀ h : Param G m, (h ∈ Module.End.eigenspace (hessVec ρ (configN p r q e)) (-2) ∧
        inner ℝ h (config ρ κ p r q e) = 0) ↔ h ∈ massSpace (config ρ κ p r q e)) := by
  have hκ0 := (kappa_pos hinj hd hκ).ne'
  have hn : (0 : ℝ) < (Fintype.card G : ℝ) / d := by
    have : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  have hrange : Module.End.eigenspace (hessVec ρ (configN p r q e)) (-2)
      = LinearMap.range (massMap (config ρ κ p r q e)) := by
    ext h
    rw [Module.End.mem_eigenspace_iff]
    constructor
    · intro hh
      -- each block is a multiple of `N_i`
      have hb : ∀ j, ∃ c : ℝ, blockProj ρ j h = c • configN p r q e j := by
        intro j
        have := congrArg (blockProj ρ j) hh
        rw [blockProj_hessVec hS hd, map_smul] at this
        have hmem : blockProj ρ j h ∈ Module.End.eigenspace (hessOp (configN p r q e j)) (-2) :=
          Module.End.mem_eigenspace_iff.2 this
        rw [configN, (hessOp_spectrum (unit_p_dot hF _) (unit_q_dot hq _ _)
          (unit_r_dot hF _)).1] at hmem
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
        exact ⟨c, hc.symm⟩
      choose c hc using hb
      -- the part off the blocks vanishes
      have hp0 : blockPerp ρ h = 0 := by
        have := congrArg (blockPerp ρ) hh
        rw [blockPerp_hessVec hS hd, map_smul] at this
        have h4 : (4 : ℝ) • blockPerp ρ h = 0 := by
          rw [show (4 : ℝ) = 2 - (-2) by norm_num, sub_smul, this, sub_self]
        exact (smul_eq_zero.1 h4).resolve_left (by norm_num)
      refine ⟨fun j ↦ c j / κ, ?_⟩
      rw [eq_sum_add_perpPart ρ h, hp0, add_zero, massMap_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hc, ← neuronEmb_config, map_smul, map_smul, smul_smul, div_mul_cancel₀ _ hκ0]
    · rintro ⟨ξ, rfl⟩
      rw [massMap_apply, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, ← neuronEmb_config, hessVec_neuronEmb hS hd, map_smul, configN,
        hessOp_normingMap (unit_p_dot hF _) (unit_q_dot hq _ _) (unit_r_dot hF _)]
      simp only [map_smul, smul_smul]
      congr 1; ring
  refine ⟨hrange, fun h ↦ ?_⟩
  rw [hrange]
  constructor
  · rintro ⟨⟨ξ, rfl⟩, h0⟩
    refine ⟨ξ, ?_, rfl⟩
    rw [inner_massMap_config hS hF hq] at h0
    have h3 : 3 * ((Fintype.card G : ℝ) / d) * κ ^ 2 ≠ 0 := by positivity
    exact (mul_eq_zero.1 h0).resolve_left h3
  · rintro ⟨ξ, hξ, rfl⟩
    refine ⟨⟨ξ, rfl⟩, ?_⟩
    rw [inner_massMap_config hS hF hq, show ∑ i, ξ i = 0 from hξ, mul_zero]

/-- **`prop:Hgen`** ("Hessian spectrum"): off the scalings `H ≥ 0`: if `h ⊥ θ_i` for every `i`,
then `hᵀ H(θ(𝓕)) h ≥ 0`. Together with `eigenspace_neg_two_hessVec`, the only negative directions
of `H` are the `θ_i` (on `θ^⊥`: the mass transfers). -/
theorem lagHess_nonneg_of_perp_neurons (hS : SchurOrthogonal ρ) (hinj : Function.Injective ρ)
    (hd : 0 < d) (hF : BalancedRankOneFrame p r)
    (hq : ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0)
    (hκ : κ ^ 3 = (d : ℝ) ^ 2 / (2 * Fintype.card ι * ((d : ℝ) - chiMax ρ))) {h : Param G m}
    (hh : ∀ i, inner ℝ h (neuronPart (config ρ κ p r q e) i) = 0) :
    0 ≤ lagHess (mu0 ρ κ) (activeSet (Smax ρ)) (config ρ κ p r q e) h h := by
  have hκ0 := (kappa_pos hinj hd hκ).ne'
  have hn : (0 : ℝ) < (Fintype.card G : ℝ) / d := by
    have : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  rw [lagHess_self_decomp hS hinj hd hκ]
  have hblock : ∀ i, 0 ≤ ((Fintype.card G : ℝ) / d)
      * inner3 (hessOp (configN p r q e i) (blockProj ρ i h)) (blockProj ρ i h) := by
    intro i
    have h0 := hh i
    rw [← neuronEmb_config, real_inner_comm, inner_neuronEmb_eq ρ hd, map_smul,
      LinearMap.smul_apply, smul_eq_mul, inner3_comm] at h0
    have h1 : inner3 (blockProj ρ i h) (configN p r q e i) = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd h hn.ne'
      · exact (mul_eq_zero.1 h).resolve_left hκ0
    have := hessOp_nonneg (unit_p_dot hF (e i).1) (unit_q_dot hq (e i).1 (e i).2)
      (unit_r_dot hF (e i).1) h1
    exact mul_nonneg hn.le this
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hblock i
  have := real_inner_self_nonneg (x := blockPerp ρ h)
  linarith

end Network


end General

end O56

end MAIS05
