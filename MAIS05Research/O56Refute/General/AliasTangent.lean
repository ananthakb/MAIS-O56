module

public import MAIS05Research.O56Refute.General.S3Corollaries

/-!
# `prop:alias`: the twist `P_g` fixes `span(x₀, T₀)`

Paper `o56.tex`, §9, `prop:alias`: "… `K̃_C(ρ(g)R₁, R₂) = P_g K̃_C(R₁,R₂) P_gᵀ` for an orthogonal
`P_g` acting only on the coordinates outside `V_{[ρ]}³` and fixing `span(x₀, T₀)`". Here `x₀` is the
base point of the family and `T₀ = DΦ(0)` its tangent vectors.

`General/AliasingGeneral.lean` proves that `P_{g,h}` (`twistG`) fixes every parameter in
`V_{[ρ]}³` (`twistG_of_isRhoParam`) and that `L(R)` preserves `V_{[ρ]}³`
(`isRhoParam_rotAct`), but not that the tangent vectors lie in `V_{[ρ]}³`. This file closes that
step:

* `rhoPerpL ρ`: the linear map taking the `V_{[ρ]}^⟂`-parts of all slots; `isRhoParam_iff`:
  `θ ∈ V_{[ρ]}³ ↔ rhoPerpL ρ θ = 0`; `rhoParamSub ρ` is `V_{[ρ]}³` as a submodule.
* `isRhoParam_of_hasDerivAt`: the velocity `c'(t₀)` of a curve `c` lying in `V_{[ρ]}³` lies in
  `V_{[ρ]}³`; `isRhoParam_fderiv`: likewise `range DΦ(p) ⊆ V_{[ρ]}³` for every map `Φ` into
  `V_{[ρ]}³` differentiable at `p`.
* `familyTangent ρ θ₀ blk x`: the tangent vectors at `x` of the family `{L(R) θ₀}` of
  `thm:config`(6) (velocities `c'(0)` of curves `c` in the family with `c(0) = x`);
  `familyTangent_subset`: they lie in `V_{[ρ]}³` when `θ₀ ∈ V_{[ρ]}³`.
* `twistG_fix_span_familyTangent`: `P_{g,h}` fixes `span(x, T_x)` for every point `x = L(R)θ₀`
  of the family; with `x = x₀ = θ₀`, `T₀ = T_{x₀}`, this is the clause "fixing `span(x₀, T₀)`".
* `twistG_fix_span_fderiv`: the same for any differentiable parametrization `Φ` of the family
  (`T_p = range DΦ(p)`).
* `S₃`: `twistG_fix_span_famD`: for the `S₃` family `fam : ℝ⁷ → Θ₁₀` and every `p`, `P_{g,h}` fixes
  `span(fam p, range DΦ(p))`, in particular `span(x₀, T₀)` at `p = 0`.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

namespace General

variable {G : Type} [Group G] [Fintype G] {d m : ℕ}

/-- The `V_{[ρ]}^⟂`-parts of all slot functions of a parameter. -/
def rhoPerpL (ρ : OrthRep G d) : Param G m →ₗ[ℝ] Param G m where
  toFun θ := WithLp.toLp 2 fun x ↦ perpPart ρ (fun a ↦ θ (x.1, x.2.1, a)) x.2.2
  map_add' θ θ' := by
    ext x
    have := congrFun (perpPart_add (ρ := ρ) (fun a ↦ θ (x.1, x.2.1, a))
      (fun a ↦ θ' (x.1, x.2.1, a))) x.2.2
    simp only [PiLp.add_apply]
    exact this
  map_smul' c θ := by
    ext x
    have := congrFun (perpPart_smul (ρ := ρ) c (fun a ↦ θ (x.1, x.2.1, a))) x.2.2
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
    exact this

/-- `θ ∈ V_{[ρ]}³` iff its `V_{[ρ]}^⟂`-parts vanish. (Used for `prop:alias` (Aliasing).) -/
lemma isRhoParam_iff (ρ : OrthRep G d) (θ : Param G m) :
    IsRhoParam ρ θ ↔ rhoPerpL ρ θ = 0 := by
  constructor
  · intro hθ
    ext ⟨i, s, g⟩
    simp only [rhoPerpL, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, PiLp.zero_apply]
    fin_cases s
    · exact congrFun (hθ i).1 g
    · exact congrFun (hθ i).2.1 g
    · exact congrFun (hθ i).2.2 g
  · intro h i
    have e : ∀ s : Fin 3, ∀ g, perpPart ρ (fun a ↦ θ (i, s, a)) g = 0 := fun s g ↦ by
      have := congrArg (fun z : Param G m ↦ z (i, s, g)) h
      simpa [rhoPerpL] using this
    exact ⟨funext (e 0), funext (e 1), funext (e 2)⟩

/-- `V_{[ρ]}³` as a submodule of `Θ_m`. -/
def rhoParamSub (ρ : OrthRep G d) : Submodule ℝ (Param G m) := LinearMap.ker (rhoPerpL ρ)

/-- Auxiliary lemma for `prop:alias` (Aliasing). -/
lemma mem_rhoParamSub (ρ : OrthRep G d) (θ : Param G m) :
    θ ∈ rhoParamSub ρ ↔ IsRhoParam ρ θ := by
  rw [rhoParamSub, LinearMap.mem_ker, isRhoParam_iff]

/-- **Velocities of curves in `V_{[ρ]}³` lie in `V_{[ρ]}³`.** (Used for `prop:alias` (Aliasing):
the tangent vectors `T₀` of the family lie in `V_{[ρ]}³`.) -/
theorem isRhoParam_of_hasDerivAt (ρ : OrthRep G d) {c : ℝ → Param G m} {v : Param G m} {t₀ : ℝ}
    (hc : ∀ t, IsRhoParam ρ (c t)) (hv : HasDerivAt c v t₀) : IsRhoParam ρ v := by
  rw [isRhoParam_iff]
  let L : Param G m →L[ℝ] Param G m := LinearMap.toContinuousLinearMap (rhoPerpL ρ)
  have h1 : HasDerivAt (fun t ↦ L (c t)) (L v) t₀ := L.hasFDerivAt.comp_hasDerivAt t₀ hv
  have h0 : (fun t ↦ L (c t)) = fun _ ↦ (0 : Param G m) := by
    funext t
    exact (isRhoParam_iff ρ _).1 (hc t)
  rw [h0] at h1
  exact h1.unique (hasDerivAt_const t₀ 0)

/-- **`range DΦ(p) ⊆ V_{[ρ]}³`** for every map `Φ` into `V_{[ρ]}³` with derivative `D` at `p`.
(Used for `prop:alias` (Aliasing).) -/
theorem isRhoParam_fderiv (ρ : OrthRep G d) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : E → Param G m} {D : E →L[ℝ] Param G m} {p : E} (hΦ : ∀ q, IsRhoParam ρ (Φ q))
    (hD : HasFDerivAt Φ D p) (x : E) : IsRhoParam ρ (D x) := by
  have hc : HasDerivAt (fun t : ℝ ↦ Φ (p + t • x)) (D x) 0 := by
    have hl : HasDerivAt (fun t : ℝ ↦ p + t • x) x 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const x).const_add p
    have hD' : HasFDerivAt Φ D (p + (0 : ℝ) • x) := by simpa using hD
    exact hD'.comp_hasDerivAt (0 : ℝ) hl
  exact isRhoParam_of_hasDerivAt ρ (fun t ↦ hΦ _) hc

variable {ι : Type*} [Fintype ι]

/-- The tangent vectors at `x` of the family `{L(R₁, R₂, R₃) θ₀}` of `thm:config`(6): the
velocities `c'(0)` of differentiable curves `c` in the family with `c(0) = x` (for `x = x₀`, these
are the paper's `T₀`). -/
def familyTangent (ρ : OrthRep G d) (θ₀ : Param G m) (blk : Fin m → ι) (x : Param G m) :
    Set (Param G m) :=
  {v | ∃ c : ℝ → Param G m, (∀ t, ∃ R₁ R₂ : Matrix (Fin d) (Fin d) ℝ,
      ∃ R₃ : ι → Matrix (Fin d) (Fin d) ℝ, c t = rotAct ρ R₁ R₂ R₃ blk θ₀) ∧
    c 0 = x ∧ HasDerivAt c v 0}

variable {ρ : OrthRep G d} (hS : SchurOrthogonal ρ) (hd : 0 < d)
include hS hd

/-- **The tangent vectors of the family lie in `V_{[ρ]}³`** (`prop:alias`, "`T₀ ⊆ V_{[ρ]}³`"),
for any base point `θ₀ ∈ V_{[ρ]}³` (e.g. `θ(𝓕)`). -/
theorem familyTangent_subset {θ₀ : Param G m} (hθ₀ : IsRhoParam ρ θ₀) (blk : Fin m → ι)
    (x : Param G m) {v : Param G m} (hv : v ∈ familyTangent ρ θ₀ blk x) : IsRhoParam ρ v := by
  obtain ⟨c, hc, -, hcv⟩ := hv
  refine isRhoParam_of_hasDerivAt ρ (fun t ↦ ?_) hcv
  obtain ⟨R₁, R₂, R₃, h⟩ := hc t
  rw [h]
  exact isRhoParam_rotAct hS hd blk hθ₀

/-- `span(θ, T) ⊆ V_{[ρ]}³` when `θ ∈ V_{[ρ]}³` and `T ⊆ V_{[ρ]}³`, and then `P_{g,h}` fixes it.
(Used for `prop:alias` (Aliasing).) -/
lemma twistG_fix_span {θ : Param G m} {T : Set (Param G m)} (hθ : IsRhoParam ρ θ)
    (hT : ∀ v ∈ T, IsRhoParam ρ v) (g h : G) {x : Param G m}
    (hx : x ∈ Submodule.span ℝ (insert θ T)) : twistG ρ g h x = x := by
  have hle : Submodule.span ℝ (insert θ T) ≤ rhoParamSub ρ := by
    refine Submodule.span_le.2 fun y hy ↦ ?_
    rcases hy with rfl | hy
    · exact (mem_rhoParamSub ρ _).2 hθ
    · exact (mem_rhoParamSub ρ _).2 (hT y hy)
  exact twistG_of_isRhoParam hS hd g h ((mem_rhoParamSub ρ x).1 (hle hx))

/-- **`prop:alias`: `P_g` fixes `span(x₀, T₀)`.** For a base point `θ₀ ∈ V_{[ρ]}³` (e.g. `θ(𝓕)`,
`isRhoParam_config`) and every point `x = L(R)θ₀` of the family `{L(R)θ₀}` of `thm:config`(6), the
twist `P_{g,h}` (`twistG`) fixes every vector of `span(x, T_x)`, `T_x` the tangent vectors of the
family at `x` (`familyTangent`). With `x = x₀ = θ₀` this is the clause "fixing `span(x₀, T₀)`". -/
theorem twistG_fix_span_familyTangent {θ₀ : Param G m} (hθ₀ : IsRhoParam ρ θ₀) (blk : Fin m → ι)
    (R₁ R₂ : Matrix (Fin d) (Fin d) ℝ) (R₃ : ι → Matrix (Fin d) (Fin d) ℝ) (g h : G)
    {y : Param G m} (hy : y ∈ Submodule.span ℝ
      (insert (rotAct ρ R₁ R₂ R₃ blk θ₀) (familyTangent ρ θ₀ blk (rotAct ρ R₁ R₂ R₃ blk θ₀)))) :
    twistG ρ g h y = y :=
  twistG_fix_span hS hd (isRhoParam_rotAct hS hd blk hθ₀)
    (fun _ hv ↦ familyTangent_subset hS hd hθ₀ blk _ hv) g h hy

/-- **`prop:alias`: `P_g` fixes `span(Φ(p), range DΦ(p))`** for any parametrization `Φ` of a
family in `V_{[ρ]}³` (e.g. `Φ(R) = L(R)θ(𝓕)`) that is differentiable at `p` with derivative `D`. -/
theorem twistG_fix_span_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : E → Param G m} {D : E →L[ℝ] Param G m} {p : E} (hΦ : ∀ q, IsRhoParam ρ (Φ q))
    (hD : HasFDerivAt Φ D p) (g h : G) {y : Param G m}
    (hy : y ∈ Submodule.span ℝ (insert (Φ p) (Set.range D))) : twistG ρ g h y = y :=
  twistG_fix_span hS hd (hΦ p) (by rintro _ ⟨x, rfl⟩; exact isRhoParam_fderiv ρ hΦ hD x) g h hy

omit hS hd

/-! ## `S₃` -/

/-- Every point of the `S₃` family lies in `V_std³`. (Used for `prop:alias` (Aliasing), `S₃`.) -/
lemma isRhoParam_fam (p : EuclideanSpace ℝ (Fin 7)) : IsRhoParam rhoS3 (fam p) := by
  rw [← config_eq_fam]
  exact isRhoParam_config schur_rhoS3 two_pos _ _ _ _ _

/-- **`prop:alias`, `S₃`: `P_{g,h}` fixes `span(x₀, T₀)`.** For the `S₃` family
`Φ = fam : ℝ⁷ → Θ₁₀` and every `p`, the twist `P_{g,h}` fixes every vector of
`span(Φ(p), range DΦ(p))`; at `p = 0` this is `span(x₀, T₀)`. -/
theorem twistG_fix_span_famD (p : EuclideanSpace ℝ (Fin 7)) (g h : S3) {y : Param S3 10}
    (hy : y ∈ Submodule.span ℝ (insert (fam p) (Set.range (famD p)))) :
    twistG rhoS3 g h y = y :=
  twistG_fix_span_fderiv schur_rhoS3 two_pos isRhoParam_fam (hasFDerivAt_famD p) g h hy

end General

end O56

end MAIS05
