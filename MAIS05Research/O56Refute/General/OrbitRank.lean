module

public import MAIS05Research.O56Refute.General.Orbit

/-!
# `thm:config`(6): the orbit map has constant rank along the group

Paper: `paper/o56.tex`, §9 `thm:config`(6): the orbit "is a compact embedded submanifold of
`Θ_{ℓd}`". Mathlib has no embedded submanifolds and no Lie-group structure on `O(d)`; the standard
proof is that the orbit map of a compact group has constant rank (by equivariance). This file
proves that constant-rank statement for the `C^∞` orbit map `orbitMap` of `General/Orbit.lean`:

* `ambMulL g`: left multiplication `M ↦ g M` (componentwise) on the ambient matrix space;
* `orbitMap_ambMul`: equivariance `Φ(g M) = L(g) Φ(M)` on the whole ambient space;
* `fderiv_orbitMap_ambMul`: `DΦ(g)(g H) = L(g) DΦ(1)(H)`;
* `skewSub`: triples of skew-symmetric matrices (the Lie algebra of `O(d)² × O(d)^ℓ`), and
  `tangentSub g = g · skewSub` (the tangent space of the group at `g`);
* `finrank_orbit_tangent`: for every `g ∈ O(d)² × O(d)^ℓ`,
  `dim DΦ(g)(T_g) = dim DΦ(1)(T_1)`: the rank of the orbit map restricted to the tangent spaces of
  the group is constant (and the image at `g` is `L(g)` of the image at `1`,
  `map_fderiv_tangentSub`).

The identification of `tangentSub g` with the tangent space of the group `O(d)^{2+ℓ}` at `g` is
the standard one (`T_g O(d) = g 𝔬(d)`); it is a definition here, not a theorem.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

namespace General

variable {G : Type} [Group G] [Fintype G] {d m : ℕ} {ι : Type*} [Fintype ι]

/-- Componentwise left multiplication `M ↦ g M` on the ambient space. -/
def ambMul (g M : Amb ι d) : Amb ι d :=
  ((Matrix.of.symm (Matrix.of g.1.1 * Matrix.of M.1.1),
      Matrix.of.symm (Matrix.of g.1.2 * Matrix.of M.1.2)),
    fun j ↦ Matrix.of.symm (Matrix.of (g.2 j) * Matrix.of (M.2 j)))

/-- `M ↦ g M` as a linear map. -/
def ambMulL (g : Amb ι d) : Amb ι d →ₗ[ℝ] Amb ι d where
  toFun := ambMul g
  map_add' M N := by
    ext <;> simp [ambMul, Matrix.mul_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c M := by
    ext <;> simp [ambMul, Matrix.mul_apply, Finset.mul_sum, mul_left_comm]

/-- Auxiliary lemma for `thm:config`(6) (Single-irrep configurations). -/
lemma ambMul_oneAmb (g : Amb ι d) : ambMul g oneAmb = g := by
  simp only [ambMul, oneAmb]
  rw [show Matrix.of (fun i j : Fin d ↦ if i = j then (1 : ℝ) else 0) = 1 from rfl]
  simp

variable {ρ : OrthRep G d} (hS : SchurOrthogonal ρ) (hd : 0 < d) {κ : ℝ} {p r : ι → Fin d → ℝ}
  {q : ι → Fin d → Fin d → ℝ} {e : Fin m ≃ ι × Fin d}

variable (ρ) in
/-- `L(g)` as a continuous linear map on `Θ_m`. -/
def rotActL (g : Amb ι d) (blk : Fin m → ι) : Param G m →L[ℝ] Param G m :=
  LinearMap.toContinuousLinearMap
    { toFun := rotAct ρ (Matrix.of g.1.1) (Matrix.of g.1.2) (fun j ↦ Matrix.of (g.2 j)) blk
      map_add' := rotAct_add
      map_smul' := rotAct_smul }

include hS hd

/-- **Equivariance of the orbit map** on the whole ambient space: `Φ(g M) = L(g) Φ(M)`. (Used for
`thm:config`(6) (Single-irrep configurations).) -/
theorem orbitMap_ambMul (g M : Amb ι d) :
    orbitMap ρ κ p r q e (ambMul g M)
      = rotActL ρ g (fun i ↦ (e i).1) (orbitMap ρ κ p r q e M) := by
  simp only [rotActL, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  rw [orbitMap_eq_rotAct hS hd, orbitMap_eq_rotAct hS hd, rotAct_rotAct hS hd]
  simp only [ambMul, Equiv.apply_symm_apply]

/-- `DΦ(g M) ∘ (g ·) = L(g) ∘ DΦ(M)`; at `M = 1`: `DΦ(g)(g H) = L(g) DΦ(1)(H)`. (Used for
`thm:config`(6) (Single-irrep configurations).) -/
theorem fderiv_orbitMap_ambMul (g : Amb ι d) (H : Amb ι d) :
    fderiv ℝ (orbitMap ρ κ p r q e) g (ambMulL g H)
      = rotActL ρ g (fun i ↦ (e i).1) (fderiv ℝ (orbitMap ρ κ p r q e) oneAmb H) := by
  set Φ := orbitMap ρ κ p r q e
  set mg : Amb ι d →L[ℝ] Amb ι d := LinearMap.toContinuousLinearMap (ambMulL g)
  have hΦ : Differentiable ℝ Φ := contDiff_orbitMap.differentiable (by simp)
  have hfun : Φ ∘ mg = rotActL ρ g (fun i ↦ (e i).1) ∘ Φ := by
    funext M; exact orbitMap_ambMul hS hd g M
  have h1 : HasFDerivAt (Φ ∘ mg) ((fderiv ℝ Φ (mg oneAmb)).comp mg) oneAmb :=
    (hΦ _).hasFDerivAt.comp oneAmb mg.hasFDerivAt
  have h2 : HasFDerivAt (rotActL ρ g (fun i ↦ (e i).1) ∘ Φ)
      ((rotActL ρ g (fun i ↦ (e i).1)).comp (fderiv ℝ Φ oneAmb)) oneAmb :=
    (rotActL ρ g _).hasFDerivAt.comp oneAmb (hΦ _).hasFDerivAt
  rw [hfun] at h1
  have := congrArg (fun L : Amb ι d →L[ℝ] Param G m ↦ L H) (h1.unique h2)
  simp only [ContinuousLinearMap.comp_apply] at this
  have hmg : mg oneAmb = g := ambMul_oneAmb g
  rw [hmg] at this
  exact this

omit hS hd

/-- Triples of skew-symmetric matrices: the Lie algebra of `O(d)² × O(d)^ℓ`. -/
def skewSub (ι : Type*) (d : ℕ) : Submodule ℝ (Amb ι d) where
  carrier := {M | (∀ i j, M.1.1 i j = -M.1.1 j i) ∧ (∀ i j, M.1.2 i j = -M.1.2 j i) ∧
    ∀ k i j, M.2 k i j = -M.2 k j i}
  add_mem' := by
    rintro M N ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun k i j ↦ ?_⟩
    · simp only [Prod.fst_add, Pi.add_apply, h1 i j, k1 i j]; ring
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, h2 i j, k2 i j]; ring
    · simp only [Prod.snd_add, Pi.add_apply, h3 k i j, k3 k i j]; ring
  zero_mem' := ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
  smul_mem' := by
    rintro c M ⟨h1, h2, h3⟩
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun k i j ↦ ?_⟩
    · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, h1 i j]; ring
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, h2 i j]; ring
    · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, h3 k i j]; ring

/-- The tangent space `g · skewSub` of the group at `g`. -/
def tangentSub (g : Amb ι d) : Submodule ℝ (Amb ι d) := (skewSub ι d).map (ambMulL g)

include hS hd

/-- The image of the tangent space at `g` under `DΦ(g)` is `L(g)` of the image at `1`. (Used for
`thm:config`(6) (Single-irrep configurations).) -/
theorem map_fderiv_tangentSub (g : Amb ι d) :
    (tangentSub g).map (fderiv ℝ (orbitMap ρ κ p r q e) g : Amb ι d →ₗ[ℝ] Param G m)
      = ((skewSub ι d).map (fderiv ℝ (orbitMap ρ κ p r q e) oneAmb : Amb ι d →ₗ[ℝ] Param G m)).map
          (rotActL ρ g (fun i ↦ (e i).1) : Param G m →ₗ[ℝ] Param G m) := by
  rw [tangentSub, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun H ↦ ?_
  exact fderiv_orbitMap_ambMul hS hd g H

/-- **Constant rank of the orbit map along the group** (`thm:config`(6), the input of "the orbit
is an embedded submanifold"): for every `g ∈ O(d)² × O(d)^ℓ`,
`dim DΦ(g)(T_g) = dim DΦ(1)(T_1)`. -/
theorem finrank_orbit_tangent {g : Amb ι d} (hg : g ∈ orthSet ι d) :
    Module.finrank ℝ ((tangentSub g).map
        (fderiv ℝ (orbitMap ρ κ p r q e) g : Amb ι d →ₗ[ℝ] Param G m))
      = Module.finrank ℝ ((skewSub ι d).map
        (fderiv ℝ (orbitMap ρ κ p r q e) oneAmb : Amb ι d →ₗ[ℝ] Param G m)) := by
  rw [map_fderiv_tangentSub hS hd]
  obtain ⟨h₁, h₂, h₃⟩ := hg
  have hinj : Function.Injective (rotActL ρ g (fun i ↦ (e i).1) : Param G m →ₗ[ℝ] Param G m) := by
    intro x y hxy
    have h : ‖rotActL ρ g (fun i ↦ (e i).1) (x - y)‖ = 0 := by
      rw [map_sub]; exact norm_eq_zero.2 (sub_eq_zero.2 hxy)
    simp only [rotActL, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk] at h
    rw [norm_rotAct hS hd h₁ h₂ h₃] at h
    exact sub_eq_zero.1 (norm_eq_zero.1 h)
  exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _).symm

end General

end O56

end MAIS05
