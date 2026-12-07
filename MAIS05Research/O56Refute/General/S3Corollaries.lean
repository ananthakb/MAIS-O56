module

public import MAIS05Research.O56Refute.General.AliasingGeneral
public import MAIS05Research.O56Refute.General.S3Instance
public import MAIS05Research.O56Refute.Structure.Aliasing

/-!
# Beyond `S₃`: the general results instantiated at `S₃`

* `classWeight_fam_sgn_general`: `b_sgn(Φ(p)) = 0` for the `S₃` family, derived from the general
  `thm:config`(4) (`thm_config_4_other'`, no irreducibility hypothesis); it agrees with
  `Family.classWeight_fam_sgn`, which was proved directly.
* `prop_alias_S3_basic`: Prop. `prop:alias` for `S₃` in the **basic** model `Θ₁₀` (the extended
  model version is `Alias.Ktil_rho_mul`): the general `prop_alias` at `ρ = std`, `S` = the
  transpositions (`𝒜_S = Afam`), base point `θ(𝓕) = fam 0`.
* `perpPart_rhoS3`: for `S₃` the `V_std^⟂`-part of `f` is its trivial-plus-sign part (Fourier
  inversion `Alias.s3_inversion`); hence `twistG_rhoS3_of_sgn`: `P_{g,h} = I` whenever
  `sgn g = sgn h = 1`, in particular for the `3`-cycle `r` ("`P_r = I`").
* `transportedK_S3_periodic_left/right`, `transportedGram_S3_periodic_left/right`: with
  `ρ(r) = R_{2π/3}`, the transported operator `K̃_C` and the transported Gram form `Γ̃` of the basic
  model, at `L = L(R_α, R_β, R₃)`, are `2π/3`-periodic in `α` and in `β` ("In particular, for
  `S₃` … `Γ̃` is `2π/3`-periodic in `α` and in `β`"). (The Fourier-support statement is proved for
  the extended model in `Structure/Aliasing.lean`.)
-/

@[expose] public noncomputable section

open Finset Real

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

namespace General

/-- `sgn ≠ std` as conjugation classes. (Used for `prop:alias` (Aliasing) and `thm:config`(4)
(Single-irrep configurations), `S₃` instance.) -/
lemma sgnClass_ne_std : sgnClass ≠ conjClass (chiC rhoS3) := by
  intro h
  have hmem : sgnChar ∈ conjClass (chiC rhoS3) := h ▸ Set.mem_insert _ _
  rcases hmem with h1 | h1 <;> have := congrFun h1 1 <;>
    norm_num [sgnChar, chiC, chi_one, map_ofNat] at this

/-- **`thm:config`(4) at `S₃`, from the general theorem**: `b_sgn(Φ(p)) = 0` for every `p`. -/
theorem classWeight_fam_sgn_general (p : EuclideanSpace ℝ (Fin 7)) :
    classWeight .quad (fam p) sgnClass = 0 := by
  rw [← config_eq_fam]
  exact thm_config_4_other' schur_rhoS3 injective_rhoS3 le_rfl (pentagonFrame _ _) (hq_fam p)
    hκ_S3 sgnClass_mem_RG sgnClass_ne_std

/-- Consistency: the general derivation has the same statement as the direct one
(`classWeight_fam_sgn`, `Family.lean`). -/
example (p : EuclideanSpace ℝ (Fin 7)) :
    classWeight_fam_sgn p = classWeight_fam_sgn_general p := rfl

/-! ## `prop:alias` in the basic model `Θ₁₀` -/

/-- The block of each neuron of the `S₃` family. -/
def blkS3 (i : Fin 10) : Fin 5 := (pairIdx i).1

/-- Auxiliary lemma for `prop:alias` (Aliasing) and `thm:config`(4) (Single-irrep configurations),
`S₃` instance. -/
lemma isRhoParam_fam0 : IsRhoParam rhoS3 (fam 0) := by
  rw [← config_eq_fam]
  exact isRhoParam_config schur_rhoS3 two_pos _ _ _ _ _

/-- Auxiliary lemma for `prop:alias` (Aliasing) and `thm:config`(4) (Single-irrep configurations),
`S₃` instance. -/
lemma Smax_conj_rhoS3 : ∀ s ∈ Smax rhoS3, ∀ k : S3, k * s * k⁻¹ ∈ Smax rhoS3 :=
  Smax_conj rhoS3

/-- **Proposition `prop:alias`, `S₃`, basic model `Θ₁₀`.** For all `g, h ∈ S₃`, all `2 × 2`
matrices `L, R` and hidden rotations `R₃`, with `Φ(L, R, R₃) = L(L, R, R₃) θ(𝓕)` and the
transported operator `K̃_C` on `Θ₁₀`:
`K̃_C(ρ(g)L, ρ(h)R, R₃)[P v, P w] = K̃_C(L, R, R₃)[v, w]`, `P = P_{g,h}` (`twistG`). -/
theorem prop_alias_S3_basic (μ C : ℝ) (g h : S3) (L R : Matrix (Fin 2) (Fin 2) ℝ)
    (R₃ : Fin 5 → Matrix (Fin 2) (Fin 2) ℝ) (v w : Param S3 10) :
    transportedK rhoS3 μ C Afam (fam 0) blkS3 (rho g * L) (rho h * R) R₃
        (twistG rhoS3 g h v) (twistG rhoS3 g h w)
      = transportedK rhoS3 μ C Afam (fam 0) blkS3 L R R₃ v w := by
  rw [← activeSet_Smax_rhoS3]
  exact prop_alias schur_rhoS3 two_pos Smax_conj_rhoS3 μ C isRhoParam_fam0 blkS3 g h L R R₃ v w

/-- For `S₃` the `V_std^⟂`-part of `f` is its trivial-plus-sign part. (Used for `prop:alias`
(Aliasing) and `thm:config`(4) (Single-irrep configurations), `S₃` instance.) -/
theorem perpPart_rhoS3 (f : S3 → ℝ) (z : S3) :
    perpPart rhoS3 f z = (1 / 6) * ∑ y, f y + (1 / 6) * sgnS3 z * ∑ y, sgnS3 y * f y := by
  have hX : fcoef rhoS3 f = stdMat f := by
    ext k l
    simp only [fcoef, stdMat, card_S3, Matrix.smul_apply, Matrix.sum_apply, mat_rhoS3,
      smul_eq_mul, Matrix.of_apply, Finset.mul_sum]
    norm_num
  have h := Alias.s3_inversion f z
  simp only [perpPart, coef, hX]
  have e : frobG (stdMat f) (mat rhoS3 z) = frob (stdMat f) (rho z) := rfl
  rw [e]
  linarith

/-- `P_{g,h} = I` on one slot when `sgn g = sgn h = 1`. (Used for `prop:alias` (Aliasing) and
`thm:config`(4) (Single-irrep configurations), `S₃` instance.) -/
lemma twistFun_rhoS3_of_sgn {g h : S3} (hg : sgnS3 g = 1) (hh : sgnS3 h = 1) (f : S3 → ℝ) :
    twistFun rhoS3 g h f = f := by
  funext z
  have hs : sgnS3 (g⁻¹ * z * h) = sgnS3 z := by
    rw [Alias.sgnS3_mul, Alias.sgnS3_mul, Alias.sgnS3_inv, hg, hh]; ring
  simp only [twistFun, Pi.add_apply, shiftFun, perpPart_rhoS3, hs]
  rw [eq_perpPart_add rhoS3 f z, perpPart_rhoS3]

/-- **`P_r = I`**: for `S₃`, `P_{g,h}` is the identity when `sgn g = sgn h = 1` (e.g. the
`3`-cycles), since `V_std^⟂` consists of the trivial and sign components. (Used for `prop:alias`
(Aliasing) and `thm:config`(4) (Single-irrep configurations), `S₃` instance.) -/
theorem twistG_rhoS3_of_sgn {g h : S3} (hg : sgnS3 g = 1) (hh : sgnS3 h = 1) (θ : Param S3 10) :
    twistG rhoS3 g h θ = θ := by
  refine param_ext (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [u_twistG, twistFun_rhoS3_of_sgn hg Alias.sgnS3_one]
  · rw [v_twistG, twistFun_rhoS3_of_sgn Alias.sgnS3_one hh]
  · rw [w_twistG, twistFun_rhoS3_of_sgn hg hh]

/-- **`prop:alias`, "In particular, for `S₃`"** (basic model): the transported operator is
`2π/3`-periodic in the left frame angle `α`. -/
theorem transportedK_S3_periodic_left (μ C α β : ℝ) (R₃ : Fin 5 → Matrix (Fin 2) (Fin 2) ℝ)
    (v w : Param S3 10) :
    transportedK rhoS3 μ C Afam (fam 0) blkS3 (rotM (α + 2 * π / 3)) (rotM β) R₃ v w
      = transportedK rhoS3 μ C Afam (fam 0) blkS3 (rotM α) (rotM β) R₃ v w := by
  have h := prop_alias_S3_basic μ C (finRotate 3) 1 (rotM α) (rotM β) R₃ v w
  rw [twistG_rhoS3_of_sgn Alias.sgnS3_finRotate Alias.sgnS3_one,
    twistG_rhoS3_of_sgn Alias.sgnS3_finRotate Alias.sgnS3_one, Alias.rho_finRotate, rotM_mul,
    show rho (1 : S3) = 1 from mat_one rhoS3, Matrix.one_mul, add_comm] at h
  exact h

/-- The transported operator is `2π/3`-periodic in the right frame angle `β`. (Used for `prop:alias`
(Aliasing) and `thm:config`(4) (Single-irrep configurations), `S₃` instance.) -/
theorem transportedK_S3_periodic_right (μ C α β : ℝ) (R₃ : Fin 5 → Matrix (Fin 2) (Fin 2) ℝ)
    (v w : Param S3 10) :
    transportedK rhoS3 μ C Afam (fam 0) blkS3 (rotM α) (rotM (β + 2 * π / 3)) R₃ v w
      = transportedK rhoS3 μ C Afam (fam 0) blkS3 (rotM α) (rotM β) R₃ v w := by
  have h := prop_alias_S3_basic μ C 1 (finRotate 3) (rotM α) (rotM β) R₃ v w
  rw [twistG_rhoS3_of_sgn Alias.sgnS3_one Alias.sgnS3_finRotate,
    twistG_rhoS3_of_sgn Alias.sgnS3_one Alias.sgnS3_finRotate, Alias.rho_finRotate, rotM_mul,
    show rho (1 : S3) = 1 from mat_one rhoS3, Matrix.one_mul, add_comm] at h
  exact h

/-- The transported Gram form `Γ̃` is `2π/3`-periodic in `α` (basic model). (Used for `prop:alias`
(Aliasing) and `thm:config`(4) (Single-irrep configurations), `S₃` instance.) -/
theorem transportedGram_S3_periodic_left (μ α β : ℝ) (R₃ : Fin 5 → Matrix (Fin 2) (Fin 2) ℝ)
    (v : Param S3 10) :
    transportedGram rhoS3 μ Afam (fam 0) blkS3 (rotM (α + 2 * π / 3)) (rotM β) R₃ v
      = transportedGram rhoS3 μ Afam (fam 0) blkS3 (rotM α) (rotM β) R₃ v := by
  have h := prop_alias_gram schur_rhoS3 two_pos Smax_conj_rhoS3 μ isRhoParam_fam0 blkS3
    (finRotate 3) 1 (rotM α) (rotM β) R₃ v
  simp only [mat_rhoS3] at h
  rw [activeSet_Smax_rhoS3, twistG_rhoS3_of_sgn Alias.sgnS3_finRotate Alias.sgnS3_one,
    Alias.rho_finRotate, rotM_mul, show rho (1 : S3) = 1 from mat_one rhoS3, Matrix.one_mul,
    add_comm] at h
  exact h

/-- The transported Gram form `Γ̃` is `2π/3`-periodic in `β` (basic model). (Used for `prop:alias`
(Aliasing) and `thm:config`(4) (Single-irrep configurations), `S₃` instance.) -/
theorem transportedGram_S3_periodic_right (μ α β : ℝ) (R₃ : Fin 5 → Matrix (Fin 2) (Fin 2) ℝ)
    (v : Param S3 10) :
    transportedGram rhoS3 μ Afam (fam 0) blkS3 (rotM α) (rotM (β + 2 * π / 3)) R₃ v
      = transportedGram rhoS3 μ Afam (fam 0) blkS3 (rotM α) (rotM β) R₃ v := by
  have h := prop_alias_gram schur_rhoS3 two_pos Smax_conj_rhoS3 μ isRhoParam_fam0 blkS3
    1 (finRotate 3) (rotM α) (rotM β) R₃ v
  simp only [mat_rhoS3] at h
  rw [activeSet_Smax_rhoS3, twistG_rhoS3_of_sgn Alias.sgnS3_one Alias.sgnS3_finRotate,
    Alias.rho_finRotate, rotM_mul, show rho (1 : S3) = 1 from mat_one rhoS3, Matrix.one_mul,
    add_comm] at h
  exact h

end General

end O56

end MAIS05
