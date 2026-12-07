module

public import MAIS05Research.O56Refute.General.OrbitRank
public import MAIS05Research.O56Refute.General.S3Instance
public import MAIS05Research.O56Refute.LocalTrap

/-!
# The `S₃` family is a torus orbit (`hyp:sosc` at `S₃`, `rem:param`)

Paper: `paper/o56.tex`, `rem:param` ("for torus orbits (the case of `S₃`) the exponential map
`ℝ^k → 𝕋^k` provides such a parametrization"), `thm:config`(6), `hyp:sosc`, §8 (the `S₃`
certificate).

The family `fam : ℝ⁷ → Θ₁₀` of `Family.lean` is the orbit of `fam 0` under the maximal torus
`SO(2)² × SO(2)⁵` (the identity component of the group `O(2)² × O(2)⁵` of `thm:config`(6)),
parametrized by the exponential map `w ↦ (R(w₀), R(w₁), (R(w_{2+j}))_j)`, `R(x)` the rotation by `x`:

* `torusAct w θ = L(R(w₀), R(w₁), (R(w_{2+j}))_j) θ` (the action `rotAct` of `thm:config`(6));
* `torusAct_fam`: `L(w) fam(p) = fam(w + p)`; `torusAct_torusAct`, `torusAct_zero`: it is an
  action of `(ℝ⁷, +)`; `norm_torusAct`: it is orthogonal; `torusLIE w`: it as a linear isometry
  equivalence; `continuous_torusAct`: it is jointly continuous;
* `famD_eq_torusAct`: `DΦ(p) = L(p) ∘ DΦ(0)` (equivariance of the derivative); hence
  `famD_injective`: `rank DΦ(p) = 7` for every `p` (from `famD_zero_injective` at `p = 0`);
* `torusTan θ`: the tangent space at `θ` of the torus orbit through `θ`, `𝔱·θ`, defined
  intrinsically (independently of any parameter `p`) as the range of the derivative at `0` of
  `w ↦ L(w) θ`; `torusTan_fam`: `torusTan (fam p) = range DΦ(p)` for **every** `p`, and
  `finrank_torusTan_fam`: it has dimension `7`;
* `starProjection_fam`: the orthogonal projection onto `span(fam p, range DΦ(p))` is
  `L(p) Π₀ L(p)⁻¹`; `continuousOn_starProjection_torusTan`: the projection
  `θ ↦ Π_{span(θ, torusTan θ)}` is continuous on `𝓜 = range fam` (via the compact parameter box,
  on which `fam` is a quotient map onto `𝓜`).
-/

@[expose] public noncomputable section

open Finset Real Set Filter Topology

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

namespace General

/-! ## Rotation matrices -/

/-- The rotation `R(x)` of `ℝ²` by the angle `x`. -/
def rot (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![cos x, -sin x; sin x, cos x]

/-- `R(a) R(b) = R(a + b)`. (Auxiliary for `hyp:sosc` at `S₃`, `rem:param`.) -/
lemma rot_mul (a b : ℝ) : rot a * rot b = rot (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, Matrix.mul_apply, Fin.sum_univ_two, cos_add, sin_add] <;> ring

/-- `R(0) = 1`. (Auxiliary for `hyp:sosc` at `S₃`, `rem:param`.) -/
lemma rot_zero : rot 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot]

/-- `R(a) ∈ O(2)`. (Auxiliary for `hyp:sosc` at `S₃`, `rem:param`.) -/
lemma rot_transpose_mul (a : ℝ) : (rot a).transpose * rot a = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [cos_sq_add_sin_sq a]

/-- `R(a) e(b) = e(a + b)`. (Auxiliary for `hyp:sosc` at `S₃`, `rem:param`.) -/
lemma rot_mulVec_ev (a b : ℝ) : (rot a).mulVec (ev b) = ev (a + b) := by
  ext k
  fin_cases k <;> simp [rot, ev, Matrix.mulVec, dotProduct, Fin.sum_univ_two, cos_add, sin_add]
  ring

/-- `a ↦ R(a)` is continuous. (Auxiliary for `hyp:sosc` at `S₃`.) -/
lemma continuous_rot : Continuous rot := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [rot] <;> fun_prop

/-! ## The torus action -/

/-- **The torus action** `L(w) = L(R(w₀), R(w₁), (R(w_{2+j}))_j)` of `ℝ⁷` on `Θ₁₀`: the action
`rotAct` of `thm:config`(6) restricted to the maximal torus `SO(2)² × SO(2)⁵`, composed with the
exponential map `w ↦ (R(w_k))_k`. -/
def torusAct (w : EuclideanSpace ℝ (Fin 7)) (θ : Param S3 10) : Param S3 10 :=
  rotAct rhoS3 (rot (w 0)) (rot (w 1)) (fun j ↦ rot (w (tIdx j))) (fun i ↦ (pairIdx i).1) θ

/-- **`fam` is the torus orbit of `fam 0`**, equivariantly: `L(w) fam(p) = fam(w + p)`. -/
theorem torusAct_fam (w p : EuclideanSpace ℝ (Fin 7)) : torusAct w (fam p) = fam (w + p) := by
  rw [torusAct, ← config_eq_fam, rotAct_config schur_rhoS3 (by norm_num), ← config_eq_fam]
  congr 1
  · funext j; simp only [pvec, rot_mulVec_ev, PiLp.add_apply]; congr 1; ring
  · funext j; simp only [rvec, rot_mulVec_ev, PiLp.add_apply]; congr 1; ring
  · funext j s; simp only [qfam, qvec, rot_mulVec_ev, PiLp.add_apply]; congr 1; ring

/-- The torus action is an action of `(ℝ⁷, +)` (`thm:config`(6) restricted to the torus). -/
theorem torusAct_torusAct (a b : EuclideanSpace ℝ (Fin 7)) (θ : Param S3 10) :
    torusAct a (torusAct b θ) = torusAct (a + b) θ := by
  simp only [torusAct]
  rw [rotAct_rotAct schur_rhoS3 (by norm_num)]
  simp only [rot_mul, PiLp.add_apply]

/-- `L(0) = id`. (Auxiliary for `hyp:sosc` at `S₃`.) -/
theorem torusAct_zero (θ : Param S3 10) : torusAct 0 θ = θ := by
  simp only [torusAct, PiLp.zero_apply, rot_zero]
  exact rotAct_one θ

/-- `L(w)` is additive. (Auxiliary for `hyp:sosc` at `S₃`.) -/
theorem torusAct_add (w : EuclideanSpace ℝ (Fin 7)) (θ h : Param S3 10) :
    torusAct w (θ + h) = torusAct w θ + torusAct w h := rotAct_add θ h

/-- `L(w)` is homogeneous. (Auxiliary for `hyp:sosc` at `S₃`.) -/
theorem torusAct_smul (w : EuclideanSpace ℝ (Fin 7)) (s : ℝ) (θ : Param S3 10) :
    torusAct w (s • θ) = s • torusAct w θ := rotAct_smul s θ

/-- `L(w)` is orthogonal (`thm:config`(6)). -/
theorem norm_torusAct (w : EuclideanSpace ℝ (Fin 7)) (θ : Param S3 10) :
    ‖torusAct w θ‖ = ‖θ‖ :=
  norm_rotAct schur_rhoS3 (by norm_num) (rot_transpose_mul _) (rot_transpose_mul _)
    (fun _ ↦ rot_transpose_mul _) θ

/-- The torus action as a linear isometry equivalence of `Θ₁₀`, with inverse `L(−w)`. (Used for
`hyp:sosc` at `S₃`.) -/
def torusLIE (w : EuclideanSpace ℝ (Fin 7)) : Param S3 10 ≃ₗᵢ[ℝ] Param S3 10 where
  toFun := torusAct w
  invFun := torusAct (-w)
  map_add' := torusAct_add w
  map_smul' := torusAct_smul w
  left_inv θ := by simp only [torusAct_torusAct, neg_add_cancel, torusAct_zero]
  right_inv θ := by simp only [torusAct_torusAct, add_neg_cancel, torusAct_zero]
  norm_map' := norm_torusAct w

/-- (Auxiliary for `hyp:sosc` at `S₃`.) -/
@[simp] lemma torusLIE_apply (w : EuclideanSpace ℝ (Fin 7)) (θ : Param S3 10) :
    torusLIE w θ = torusAct w θ := rfl

/-- (Auxiliary for `hyp:sosc` at `S₃`.) -/
@[simp] lemma torusLIE_symm_apply (w : EuclideanSpace ℝ (Fin 7)) (θ : Param S3 10) :
    (torusLIE w).symm θ = torusAct (-w) θ := rfl

/-- The torus action is jointly continuous in `(w, θ)`. (Used for `hyp:sosc` at `S₃`.) -/
theorem continuous_torusAct :
    Continuous fun z : EuclideanSpace ℝ (Fin 7) × Param S3 10 ↦ torusAct z.1 z.2 := by
  have hr : ∀ k : Fin 7, Continuous fun z : EuclideanSpace ℝ (Fin 7) × Param S3 10 ↦
      rot (z.1 k) := fun k ↦
    continuous_rot.comp ((PiLp.continuous_apply 2 _ k).comp continuous_fst)
  have hc : ∀ x : Fin 10 × Fin 3 × S3, Continuous fun z : EuclideanSpace ℝ (Fin 7) ×
      Param S3 10 ↦ z.2 x := fun x ↦ (PiLp.continuous_apply 2 _ x).comp continuous_snd
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun x ↦ ?_)
  obtain ⟨i, k, g⟩ := x
  have hF : Continuous fun z : EuclideanSpace ℝ (Fin 7) × Param S3 10 ↦
      fcoef rhoS3 (fun g ↦ z.2 (i, k, g)) := by
    unfold fcoef
    refine Continuous.const_smul (M := ℝ) (continuous_finsetSum
      (f := fun g (z : EuclideanSpace ℝ (Fin 7) × Param S3 10) ↦ z.2 (i, k, g) • mat rhoS3 g)
      _ fun g _ ↦ ?_) _
    exact (hc (i, k, g)).smul continuous_const
  have hcoef : ∀ g : S3, Continuous fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ coef rhoS3 X g := by
    intro g
    simp only [coef, frobG]
    fun_prop
  have hA : Continuous fun z : EuclideanSpace ℝ (Fin 7) × Param S3 10 ↦
      slotA (rot (z.1 0)) (rot (z.1 (tIdx (pairIdx i).1))) k := by
    fin_cases k <;> simp [slotA] <;> exact hr _
  have hB : Continuous fun z : EuclideanSpace ℝ (Fin 7) × Param S3 10 ↦
      slotB (rot (z.1 1)) (rot (z.1 (tIdx (pairIdx i).1))) k := by
    fin_cases k <;> simp [slotB] <;> exact hr _
  show Continuous fun z : EuclideanSpace ℝ (Fin 7) × Param S3 10 ↦
    perpPart rhoS3 (fun g ↦ z.2 (i, k, g)) g + coef rhoS3
      (slotA (rot (z.1 0)) (rot (z.1 (tIdx (pairIdx i).1))) k * fcoef rhoS3 (fun g ↦ z.2 (i, k, g))
        * (slotB (rot (z.1 1)) (rot (z.1 (tIdx (pairIdx i).1))) k).transpose) g
  refine Continuous.add ?_ ((hcoef g).comp ((hA.matrix_mul hF).matrix_mul hB.matrix_transpose))
  simp only [perpPart]
  exact (hc _).sub ((hcoef g).comp hF)

/-! ## Equivariance of the derivative and the tangent spaces -/

/-- **Equivariance of the derivative** (`thm:config`(6), `rem:param`): `DΦ(p) v = L(p) DΦ(0) v`. -/
theorem famD_eq_torusAct (p v : EuclideanSpace ℝ (Fin 7)) :
    famD p v = torusAct p (famD 0 v) := by
  have h1 : HasFDerivAt (fun w ↦ fam (w + p)) (famD p) 0 :=
    (hasFDerivAt_comp_add_right p).2 (by simpa using hasFDerivAt_famD p)
  have h2 : HasFDerivAt (fun w ↦ fam (w + p))
      ((torusLIE p).toContinuousLinearEquiv.toContinuousLinearMap.comp (famD 0)) 0 := by
    have : (fun w ↦ fam (w + p)) = fun w ↦ torusLIE p (fam w) := by
      funext w; rw [torusLIE_apply, torusAct_fam, add_comm]
    rw [this]
    exact (torusLIE p).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp 0
      (hasFDerivAt_famD 0)
  have := congrArg (fun L : EuclideanSpace ℝ (Fin 7) →L[ℝ] Param S3 10 ↦ L v) (h1.unique h2)
  simpa using this

/-- **The tangent space of the torus orbit through `θ`**, `𝔱·θ`: the range of the derivative at
`0` of `w ↦ L(w) θ`. It is defined for every `θ`, without reference to a parameter `p`. -/
def torusTan (θ : Param S3 10) : Submodule ℝ (Param S3 10) :=
  LinearMap.range (fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 7) ↦ torusAct w θ) 0 :
    EuclideanSpace ℝ (Fin 7) →ₗ[ℝ] Param S3 10)

/-- **`torusTan (fam p) = range DΦ(p)`** for every `p` (so `range DΦ(p)` depends only on the point
`fam p`, not on the parameter `p`). -/
theorem torusTan_fam (p : EuclideanSpace ℝ (Fin 7)) :
    torusTan (fam p) = LinearMap.range (famD p : EuclideanSpace ℝ (Fin 7) →ₗ[ℝ] Param S3 10) := by
  have h : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 7) ↦ torusAct w (fam p)) (famD p) 0 := by
    have : (fun w : EuclideanSpace ℝ (Fin 7) ↦ torusAct w (fam p)) = fun w ↦ fam (w + p) := by
      funext w; rw [torusAct_fam]
    rw [this]
    exact (hasFDerivAt_comp_add_right p).2 (by simpa using hasFDerivAt_famD p)
  rw [torusTan, h.fderiv]

/-- **`rank DΦ(p) = 7` for every `p`** (Certified computation 8.10 at `p = 0`, `famD_zero_injective`,
transported by the torus equivariance `famD_eq_torusAct`): `DΦ(p)` is injective. -/
theorem famD_injective (p : EuclideanSpace ℝ (Fin 7)) : Function.Injective (famD p) := by
  intro v v' h
  rw [famD_eq_torusAct, famD_eq_torusAct p v'] at h
  exact famD_zero_injective ((torusLIE p).injective h)

/-- `dim torusTan (fam p) = dim range DΦ(p) = 7` for every `p` (so `𝓜 = range fam` has constant
dimension `7`, and `span(θ, T_θ)` has constant dimension `8`, `θ ⟂ T_θ` by the constant norm). -/
theorem finrank_torusTan_fam (p : EuclideanSpace ℝ (Fin 7)) :
    Module.finrank ℝ (torusTan (fam p)) = 7 := by
  rw [torusTan_fam, LinearMap.finrank_range_of_inj (famD_injective p), finrank_euclideanSpace_fin]

/-- `span(fam p, range DΦ(p)) = L(p) span(fam 0, range DΦ(0))`. (Used for `hyp:sosc` at `S₃`.) -/
theorem span_sup_torusTan_fam (p : EuclideanSpace ℝ (Fin 7)) :
    Submodule.span ℝ {fam p} ⊔ torusTan (fam p)
      = (Submodule.span ℝ {fam 0} ⊔ torusTan (fam 0)).map
          ((torusLIE p).toLinearEquiv : Param S3 10 →ₗ[ℝ] Param S3 10) := by
  rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton, torusTan_fam, torusTan_fam,
    LinearMap.range_eq_map, LinearMap.range_eq_map, ← Submodule.map_comp]
  congr 1
  · simp [torusAct_fam]
  · congr 1
    refine LinearMap.ext fun v ↦ ?_
    exact famD_eq_torusAct p v

/-- The orthogonal projection onto `span(fam p, range DΦ(p))` is `L(p) Π₀ L(p)⁻¹`. (Used for
`hyp:sosc` at `S₃`, `cor:qual`.) -/
theorem starProjection_fam (p : EuclideanSpace ℝ (Fin 7)) (z : Param S3 10) :
    (Submodule.span ℝ {fam p} ⊔ torusTan (fam p)).starProjection z
      = torusAct p ((Submodule.span ℝ {fam 0} ⊔ torusTan (fam 0)).starProjection
          (torusAct (-p) z)) := by
  have key : ∀ K K' : Submodule ℝ (Param S3 10), K = K' →
      K.starProjection z = K'.starProjection z := by
    rintro K _ rfl; rfl
  refine (key _ _ (span_sup_torusTan_fam p)).trans ?_
  have h := Submodule.starProjection_map_apply (torusLIE p)
    (Submodule.span ℝ {fam 0} ⊔ torusTan (fam 0)) z
  rw [torusLIE_apply, torusLIE_symm_apply] at h
  exact h

/-- **The projections are continuous along the parameter** (`cor:qual`):
`p ↦ Π_{span(fam p, range DΦ(p))}`. -/
theorem continuous_starProjection_fam :
    Continuous fun p : EuclideanSpace ℝ (Fin 7) ↦
      (Submodule.span ℝ {fam p} ⊔ torusTan (fam p)).starProjection := by
  refine continuous_clm_apply.2 fun z ↦ ?_
  obtain ⟨P₀, hP₀⟩ : ∃ P : Param S3 10 →L[ℝ] Param S3 10,
      P = (Submodule.span ℝ {fam 0} ⊔ torusTan (fam 0)).starProjection := ⟨_, rfl⟩
  have hneg : Continuous fun p : EuclideanSpace ℝ (Fin 7) ↦
      ((-p, z) : EuclideanSpace ℝ (Fin 7) × Param S3 10) :=
    continuous_neg.prodMk continuous_const
  have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 7) ↦ torusAct (-p) z := by
    have := continuous_torusAct.comp hneg
    exact this
  have h2 : Continuous fun p : EuclideanSpace ℝ (Fin 7) ↦ P₀ (torusAct (-p) z) :=
    P₀.continuous.comp h1
  have hpair : Continuous fun p : EuclideanSpace ℝ (Fin 7) ↦
      ((p, P₀ (torusAct (-p) z)) : EuclideanSpace ℝ (Fin 7) × Param S3 10) :=
    continuous_id.prodMk h2
  have h3 : Continuous fun p : EuclideanSpace ℝ (Fin 7) ↦ torusAct p (P₀ (torusAct (-p) z)) := by
    have := continuous_torusAct.comp hpair
    exact this
  exact h3.congr fun p ↦ by rw [hP₀]; exact (starProjection_fam p z).symm

/-- `𝓜 = range fam` is the image of the compact parameter box `[0, 2π]⁷`. (Used for `hyp:sosc` at
`S₃`.) -/
lemma exists_box_preimage (p : EuclideanSpace ℝ (Fin 7)) :
    ∃ p' ∈ (WithLp.toLp 2 '' Set.pi Set.univ fun _ ↦ Set.Icc 0 (2 * π) :
      Set (EuclideanSpace ℝ (Fin 7))), fam p' = fam p := by
  refine ⟨WithLp.toLp 2 fun k ↦ toIcoMod Real.two_pi_pos 0 (p k), ⟨_, ?_, rfl⟩, ?_⟩
  · intro k _
    exact Set.Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 (p k))
  · refine fam_eq_of_cos_sin (fun k ↦ ?_) (fun k ↦ ?_)
    · simp only [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, Real.cos_sub_int_mul_two_pi]
    · simp only [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, Real.sin_sub_int_mul_two_pi]

/-- **Continuity of the projections on `𝓜 = range fam`** (the hypothesis `proj_cont` of
`SOSCHyp`, i.e. of `cor:qual`): `θ ↦ Π_{span(θ, torusTan θ)}` is continuous on `range fam`. The
map `fam` restricted to the compact box `[0, 2π]⁷` is a closed surjection onto `range fam`, and the
projection composed with `fam` is continuous (`continuous_starProjection_fam`). -/
theorem continuousOn_starProjection_torusTan :
    ContinuousOn (fun θ ↦ (Submodule.span ℝ {θ} ⊔ torusTan θ).starProjection) (Set.range fam) := by
  set S : Set (EuclideanSpace ℝ (Fin 7)) :=
    WithLp.toLp 2 '' Set.pi Set.univ fun _ ↦ Set.Icc 0 (2 * π) with hS
  have hSc : IsCompact S :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  set F := fun θ : Param S3 10 ↦ (Submodule.span ℝ {θ} ⊔ torusTan θ).starProjection with hF
  have hFc : Continuous (F ∘ fam) := continuous_starProjection_fam
  refine continuousOn_iff_isClosed.2 fun t ht ↦ ?_
  refine ⟨fam '' (S ∩ (F ∘ fam) ⁻¹' t),
    ((hSc.inter_right (ht.preimage hFc)).image continuous_fam).isClosed, ?_⟩
  ext θ
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Set.mem_range,
    Function.comp_apply]
  constructor
  · rintro ⟨hθt, p, rfl⟩
    obtain ⟨p', hp'S, hp'⟩ := exists_box_preimage p
    exact ⟨⟨p', ⟨hp'S, by rw [hp']; exact hθt⟩, hp'⟩, p, rfl⟩
  · rintro ⟨⟨p, ⟨-, hpt⟩, rfl⟩, -⟩
    exact ⟨hpt, p, rfl⟩

end General

end O56

end MAIS05
