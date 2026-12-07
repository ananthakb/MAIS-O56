module

public import MAIS05Research.O56Refute.Final
public import MAIS05Research.O56Refute.QualitativePositivity
public import MAIS05Research.O56Refute.General.Config

/-!
# `obs:strata`: the shift `t_j ↦ t_j + π/2` is an exact symmetry

Paper `o56.tex`, Appendix (numerics), `obs:strata`:

> A common shift of all `t_j` is realized by a true symmetry, and so is `t_j ↦ t_j + π/2`: it maps
> the hidden basis `{e(t_j), e(t_j + π/2)}` to `{e(t_j + π/2), −e(t_j)}`, which is undone by a swap
> within the pair and `(u, v, w) ↦ (−u, −v, w)` on one neuron (an exact argument, not a
> computation; it is not formalized in Lean).

This file formalizes that argument.

* `nsym τ ε`: a *neuron symmetry* of `Θ_m` (any `G`, `m`): relabel the neurons by a permutation
  `τ` and multiply `(u_i, v_i)` by a sign `ε_i ∈ {±1}`, keeping `w_i`. It is linear
  (`nsymL`) and orthogonal (`inner_nsym`, `norm_nsym`), it leaves every logit of the quadratic
  network unchanged (`logit_nsym`), hence every margin (`margin_nsym`), and it preserves the first-
  and second-order margin terms (`marginD1_nsym`, `marginD2_nsym`) and therefore the Hessian form
  `H`, the Gram form `Γ` and `K_C` (`Hform_nsym`, `Gform_nsym`, `Qform_nsym`) at every parameter
  and for every active set.
* `S₃`: `pairSym j` is the swap of the two neurons of pair `j` with the sign flip on the second
  one. `fam_add_pi_div_two`: `Φ(p + (π/2) e_{t_j}) = pairSym j (Φ(p))`; `famD_add_pi_div_two`:
  `DΦ(p + (π/2) e_{t_j}) = pairSym j ∘ DΦ(p)`. So `t_j ↦ t_j + π/2` is realized by an orthogonal map
  of `Θ₁₀` preserving the network, all margins, `H`, `Γ` and `K_C`, and mapping the tangent space
  `T_p` onto `T_{p + (π/2)e_{t_j}}` (`obs_strata_symmetry`).

(The common shift of all `t_j` is the hidden-rotation part of the torus action, `torusAct_fam` in
`General/S3Torus.lean`.)
-/

@[expose] public noncomputable section

open Finset Real

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

variable {G : Type} [Group G] [Fintype G] {m : ℕ}

/-! ## Neuron symmetries -/

/-- **A neuron symmetry**: `(nsym τ ε θ)_i = (ε_i u_{τ i}, ε_i v_{τ i}, w_{τ i})`. -/
def nsym (τ : Equiv.Perm (Fin m)) (ε : Fin m → ℝ) (θ : Param G m) : Param G m :=
  WithLp.toLp 2 fun x ↦ (if x.2.1 = 2 then 1 else ε x.1) * θ (τ x.1, x.2.1, x.2.2)

/-- Auxiliary lemma for `obs:strata`. -/
lemma u_nsym (τ : Equiv.Perm (Fin m)) (ε : Fin m → ℝ) (θ : Param G m) (i : Fin m) (a : G) :
    u (nsym τ ε θ) i a = ε i * u θ (τ i) a := rfl

/-- Auxiliary lemma for `obs:strata`. -/
lemma v_nsym (τ : Equiv.Perm (Fin m)) (ε : Fin m → ℝ) (θ : Param G m) (i : Fin m) (a : G) :
    v (nsym τ ε θ) i a = ε i * v θ (τ i) a := rfl

/-- Auxiliary lemma for `obs:strata`. -/
lemma w_nsym (τ : Equiv.Perm (Fin m)) (ε : Fin m → ℝ) (θ : Param G m) (i : Fin m) (a : G) :
    w (nsym τ ε θ) i a = w θ (τ i) a := by
  simp [nsym, w]

/-- The neuron symmetry as a linear map. -/
def nsymL (τ : Equiv.Perm (Fin m)) (ε : Fin m → ℝ) : Param G m →ₗ[ℝ] Param G m where
  toFun := nsym τ ε
  map_add' θ θ' := by ext x; simp [nsym, mul_add]
  map_smul' c θ := by
    ext x
    simp only [nsym, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul, RingHom.id_apply]
    ring

section Signs

variable {τ : Equiv.Perm (Fin m)} {ε : Fin m → ℝ} (hε : ∀ i, ε i ^ 2 = 1)
include hε

/-- A neuron symmetry is orthogonal. (Used for `obs:strata`.) -/
lemma inner_nsym (θ h : Param G m) : inner ℝ (nsym τ ε θ) (nsym τ ε h) = inner ℝ θ h := by
  rw [General.inner_param_eq, General.inner_param_eq]
  simp only [u_nsym, v_nsym, w_nsym]
  have e : ∀ i, (∑ a, ε i * u θ (τ i) a * (ε i * u h (τ i) a)
      + ∑ b, ε i * v θ (τ i) b * (ε i * v h (τ i) b) + ∑ c, w θ (τ i) c * w h (τ i) c)
      = ∑ a, u θ (τ i) a * u h (τ i) a + ∑ b, v θ (τ i) b * v h (τ i) b
        + ∑ c, w θ (τ i) c * w h (τ i) c := by
    intro i
    have h1 : ∀ x y : ℝ, ε i * x * (ε i * y) = x * y := fun x y ↦ by
      linear_combination (x * y) * hε i
    simp only [h1]
  simp only [e]
  exact Equiv.sum_comp τ (fun i ↦ ∑ a, u θ i a * u h i a + ∑ b, v θ i b * v h i b
    + ∑ c, w θ i c * w h i c)

/-- A neuron symmetry preserves the norm. (Used for `obs:strata`.) -/
lemma norm_nsym (θ : Param G m) : ‖nsym τ ε θ‖ = ‖θ‖ := by
  have := inner_nsym (τ := τ) hε θ θ
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

/-- **A neuron symmetry leaves the quadratic network unchanged**: `f_{nsym θ} = f_θ`, since
`(−u − v)² w = (u + v)² w` and the neurons are summed. (Used for `obs:strata`.) -/
lemma logit_nsym (θ : Param G m) (a b c : G) :
    logit .quad (nsym τ ε θ) a b c = logit .quad θ a b c := by
  simp only [logit, Activation.fn_quad, u_nsym, v_nsym, w_nsym]
  have e : ∀ i, (ε i * u θ (τ i) a + ε i * v θ (τ i) b) ^ 2 * w θ (τ i) c
      = (u θ (τ i) a + v θ (τ i) b) ^ 2 * w θ (τ i) c := fun i ↦ by
    linear_combination ((u θ (τ i) a + v θ (τ i) b) ^ 2 * w θ (τ i) c) * hε i
  simp only [e]
  exact Equiv.sum_comp τ (fun i ↦ (u θ i a + v θ i b) ^ 2 * w θ i c)

/-- A neuron symmetry leaves every margin unchanged. (Used for `obs:strata`.) -/
lemma margin_nsym (θ : Param G m) (p : G × G) (c : G) :
    margin (nsym τ ε θ) p c = margin θ p c := by
  simp only [margin, logitVec, logit_nsym hε]

/-- Auxiliary lemma for `obs:strata`. -/
lemma logitD1_nsym (θ h : Param G m) (a b c : G) :
    logitD1 (nsym τ ε θ) (nsym τ ε h) a b c = logitD1 θ h a b c := by
  simp only [logitD1, u_nsym, v_nsym, w_nsym]
  have e : ∀ i, 2 * (ε i * u θ (τ i) a + ε i * v θ (τ i) b) * (ε i * u h (τ i) a
        + ε i * v h (τ i) b) * w θ (τ i) c + (ε i * u θ (τ i) a + ε i * v θ (τ i) b) ^ 2
        * w h (τ i) c
      = 2 * (u θ (τ i) a + v θ (τ i) b) * (u h (τ i) a + v h (τ i) b) * w θ (τ i) c
        + (u θ (τ i) a + v θ (τ i) b) ^ 2 * w h (τ i) c := fun i ↦ by
    linear_combination (2 * (u θ (τ i) a + v θ (τ i) b) * (u h (τ i) a + v h (τ i) b)
      * w θ (τ i) c + (u θ (τ i) a + v θ (τ i) b) ^ 2 * w h (τ i) c) * hε i
  simp only [e]
  exact Equiv.sum_comp τ (fun i ↦ 2 * (u θ i a + v θ i b) * (u h i a + v h i b) * w θ i c
    + (u θ i a + v θ i b) ^ 2 * w h i c)

/-- Auxiliary lemma for `obs:strata`. -/
lemma logitD2_nsym (θ h : Param G m) (a b c : G) :
    logitD2 (nsym τ ε θ) (nsym τ ε h) a b c = logitD2 θ h a b c := by
  simp only [logitD2, u_nsym, v_nsym, w_nsym]
  have e : ∀ i, (ε i * u h (τ i) a + ε i * v h (τ i) b) ^ 2 * w θ (τ i) c
        + 2 * (ε i * u θ (τ i) a + ε i * v θ (τ i) b) * (ε i * u h (τ i) a + ε i * v h (τ i) b)
        * w h (τ i) c
      = (u h (τ i) a + v h (τ i) b) ^ 2 * w θ (τ i) c
        + 2 * (u θ (τ i) a + v θ (τ i) b) * (u h (τ i) a + v h (τ i) b) * w h (τ i) c :=
    fun i ↦ by
      linear_combination ((u h (τ i) a + v h (τ i) b) ^ 2 * w θ (τ i) c
        + 2 * (u θ (τ i) a + v θ (τ i) b) * (u h (τ i) a + v h (τ i) b) * w h (τ i) c) * hε i
  simp only [e]
  exact Equiv.sum_comp τ (fun i ↦ (u h i a + v h i b) ^ 2 * w θ i c
    + 2 * (u θ i a + v θ i b) * (u h i a + v h i b) * w h i c)

/-- A neuron symmetry preserves the linear margin terms `D₁q_k`. (Used for `obs:strata`.) -/
lemma marginD1_nsym (θ h : Param G m) (p : G × G) (c : G) :
    marginD1 (nsym τ ε θ) (nsym τ ε h) p c = marginD1 θ h p c := by
  simp only [marginD1, logitD1_nsym hε]

/-- A neuron symmetry preserves the quadratic margin terms `D₂q_k`. (Used for `obs:strata`.) -/
lemma marginD2_nsym (θ h : Param G m) (p : G × G) (c : G) :
    marginD2 (nsym τ ε θ) (nsym τ ε h) p c = marginD2 θ h p c := by
  simp only [marginD2, logitD2_nsym hε]

/-- A neuron symmetry preserves the Hessian form: `H(Sθ)[Sx] = H(θ)[x]`. (Used for
`obs:strata`.) -/
theorem Hform_nsym (μ₀ : ℝ) (A : Finset ((G × G) × G)) (θ x : Param G m) :
    Hform μ₀ A (nsym τ ε θ) (nsym τ ε x) = Hform μ₀ A θ x := by
  simp only [Hform, norm_nsym hε, marginD2_nsym hε]

/-- A neuron symmetry preserves the Gram form: `Γ(Sθ)[Sx] = Γ(θ)[x]`. (Used for `obs:strata`.) -/
theorem Gform_nsym (μ₀ : ℝ) (A : Finset ((G × G) × G)) (θ x : Param G m) :
    Gform μ₀ A (nsym τ ε θ) (nsym τ ε x) = Gform μ₀ A θ x := by
  simp only [Gform, Jrow, marginD1_nsym hε]

/-- A neuron symmetry preserves `K_C`: `K_C(Sθ)[Sx] = K_C(θ)[x]`. (Used for `obs:strata`.) -/
theorem Qform_nsym (μ₀ C : ℝ) (A : Finset ((G × G) × G)) (θ x : Param G m) :
    Qform μ₀ C A (nsym τ ε θ) (nsym τ ε x) = Qform μ₀ C A θ x := by
  simp only [Qform, norm_nsym hε, marginD1_nsym hε, marginD2_nsym hε]

end Signs

/-! ## `S₃`: the shift `t_j ↦ t_j + π/2` -/

/-- The swap of the two neurons `(j, 0)`, `(j, 1)` of pair `j`. -/
def pairSwap (j : Fin 5) : Equiv.Perm (Fin 10) :=
  pairIdx.trans ((Equiv.swap (j, 0) (j, 1)).trans pairIdx.symm)

/-- The sign `−1` on the neuron `(j, 1)`, `+1` elsewhere. -/
def pairSign (j : Fin 5) (i : Fin 10) : ℝ := if pairIdx i = (j, 1) then -1 else 1

/-- **The symmetry of `obs:strata`**: swap the two neurons of pair `j` and apply
`(u, v, w) ↦ (−u, −v, w)` to one of them. -/
def pairSym (j : Fin 5) : Param S3 10 →ₗ[ℝ] Param S3 10 := nsymL (pairSwap j) (pairSign j)

/-- The signs are `±1`. (Used for `obs:strata`.) -/
lemma pairSign_sq (j : Fin 5) (i : Fin 10) : pairSign j i ^ 2 = 1 := by
  unfold pairSign; split_ifs <;> norm_num

/-- `pairSwap j` swaps `(j, 0)` and `(j, 1)` in pair coordinates. (Used for `obs:strata`.) -/
lemma pairIdx_pairSwap (j : Fin 5) (i : Fin 10) :
    pairIdx (pairSwap j i) = Equiv.swap (j, 0) (j, 1) (pairIdx i) := by
  simp [pairSwap]

/-- `qvec (t + π/2) 0 = qvec t 1` and `qvec (t + π/2) 1 = −qvec t 0`: the hidden basis
`{e(t), e(t + π/2)}` goes to `{e(t + π/2), −e(t)}`. (Used for `obs:strata`.) -/
lemma qvec_add_pi_div_two (t : ℝ) :
    qvec (t + π / 2) 0 = qvec t 1 ∧ qvec (t + π / 2) 1 = -qvec t 0 := by
  refine ⟨?_, ?_⟩
  · funext k; fin_cases k <;> simp [qvec, ev]
  · funext k
    have h : t + π / 2 + π / 2 = t + π := by ring
    fin_cases k <;> simp [qvec, ev, h, Real.cos_add_pi, Real.sin_add_pi]

/-- `Pᵀ X (−Q) = −Pᵀ X Q`. (Used for `obs:strata`.) -/
lemma bil_neg_right (P : Fin 2 → ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ) (Q : Fin 2 → ℝ) :
    bil P X (-Q) = -bil P X Q := by
  simp only [bil, Pi.neg_apply, Fin.sum_univ_two]; ring

/-- `(−P)ᵀ X Q = −Pᵀ X Q`. (Used for `obs:strata`.) -/
lemma bil_neg_left (P : Fin 2 → ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ) (Q : Fin 2 → ℝ) :
    bil (-P) X Q = -bil P X Q := by
  simp only [bil, Pi.neg_apply, Fin.sum_univ_two]; ring

/-- The parameter `p + (π/2) e_{t_j}`. -/
def shiftT (j : Fin 5) (p : EuclideanSpace ℝ (Fin 7)) : EuclideanSpace ℝ (Fin 7) :=
  p + EuclideanSpace.single (tIdx j) (π / 2)

/-- Coordinates of `p + (π/2) e_{t_j}`. (Used for `obs:strata`.) -/
lemma shiftT_apply (j : Fin 5) (p : EuclideanSpace ℝ (Fin 7)) (k : Fin 7) :
    shiftT j p k = p k + if k = tIdx j then π / 2 else 0 := by
  simp [shiftT, PiLp.single_apply]

/-- **`obs:strata`, the exact argument**: `Φ(p + (π/2) e_{t_j}) = S_j Φ(p)`, where `S_j` swaps the
two neurons of pair `j` and applies `(u, v, w) ↦ (−u, −v, w)` to one of them. -/
theorem fam_add_pi_div_two (j : Fin 5) (p : EuclideanSpace ℝ (Fin 7)) :
    fam (shiftT j p) = pairSym j (fam p) := by
  have hv : ∀ j' : Fin 5, ((tIdx j' : Fin 7) : ℕ) = (j' : ℕ) + 2 := fun _ ↦ rfl
  have h0 : shiftT j p 0 = p 0 := by
    have hne : (0 : Fin 7) ≠ tIdx j := fun h ↦ by
      have := congrArg Fin.val h; rw [hv] at this; simp at this
    rw [shiftT_apply]; simp [hne]
  have h1 : shiftT j p 1 = p 1 := by
    have hne : (1 : Fin 7) ≠ tIdx j := fun h ↦ by
      have := congrArg Fin.val h; rw [hv] at this; simp at this
    rw [shiftT_apply]; simp [hne]
  have ht : ∀ j', shiftT j p (tIdx j') = p (tIdx j') + if j' = j then π / 2 else 0 := by
    intro j'
    rw [shiftT_apply]
    have hiff : tIdx j' = tIdx j ↔ j' = j := by
      constructor
      · intro h; have := congrArg Fin.val h; rw [hv, hv] at this; exact Fin.ext (by omega)
      · rintro rfl; rfl
    simp only [hiff]
  ext ⟨i, k, a⟩
  change famUVW (shiftT j p) (pairIdx i) a k
    = (if k = 2 then 1 else pairSign j i) * famUVW p (pairIdx (pairSwap j i)) a k
  rw [pairIdx_pairSwap]
  unfold pairSign
  generalize pairIdx i = js
  obtain ⟨j', s⟩ := js
  have hq := qvec_add_pi_div_two (p (tIdx j))
  by_cases hj : j' = j
  · subst hj
    fin_cases s <;> fin_cases k <;>
      simp [famUVW, h0, h1, ht, hq.1, hq.2, Equiv.swap_apply_left, Equiv.swap_apply_right,
        bil_neg_right, bil_neg_left]
  · have hsw : Equiv.swap (j, 0) (j, 1) (j', s) = (j', s) :=
      Equiv.swap_apply_of_ne_of_ne (by simp [hj]) (by simp [hj])
    have hne : ((j', s) : Fin 5 × Fin 2) ≠ (j, 1) := by simp [hj]
    rw [hsw]
    fin_cases k <;> simp [famUVW, h0, h1, ht, hj, hne]

/-- The derivative transforms the same way: `DΦ(p + (π/2) e_{t_j}) = S_j ∘ DΦ(p)`, so `S_j` maps
the tangent space `T_p = range DΦ(p)` onto `T_{p + (π/2)e_{t_j}}`. (Used for `obs:strata`.) -/
theorem famD_add_pi_div_two (j : Fin 5) (p v : EuclideanSpace ℝ (Fin 7)) :
    famD (shiftT j p) v = pairSym j (famD p v) := by
  let S : Param S3 10 →L[ℝ] Param S3 10 := LinearMap.toContinuousLinearMap (pairSym j)
  have h1 : HasFDerivAt (fun x ↦ fam (shiftT j x)) (famD (shiftT j p)) p := by
    have hs : HasFDerivAt (shiftT j) (ContinuousLinearMap.id ℝ _) p :=
      (hasFDerivAt_id p).add_const _
    have := (hasFDerivAt_famD (shiftT j p)).comp p hs
    rw [ContinuousLinearMap.comp_id] at this
    exact this
  have h2 : HasFDerivAt (fun x ↦ fam (shiftT j x)) (S.comp (famD p)) p := by
    have : (fun x ↦ fam (shiftT j x)) = fun x ↦ S (fam x) := by
      funext x; rw [fam_add_pi_div_two]; rfl
    rw [this]
    exact S.hasFDerivAt.comp p (hasFDerivAt_famD p)
  have := congrArg (fun L : EuclideanSpace ℝ (Fin 7) →L[ℝ] Param S3 10 ↦ L v) (h1.unique h2)
  simpa [S] using this

/-- **`obs:strata`: `t_j ↦ t_j + π/2` is realized by a true symmetry.** For every pair `j` and every
`p`, the linear map `S_j` (`pairSym j`: swap within pair `j`, `(u, v, w) ↦ (−u, −v, w)` on one
neuron) satisfies:
* `Φ(p + (π/2) e_{t_j}) = S_j Φ(p)` and `DΦ(p + (π/2) e_{t_j}) = S_j ∘ DΦ(p)`;
* `S_j` is orthogonal: `⟪S_j θ, S_j h⟫ = ⟪θ, h⟫`;
* `S_j` leaves the network and all margins unchanged: `f_{S_j θ} = f_θ`, `q_k(S_j θ) = q_k(θ)`;
* `S_j` preserves the Hessian form, the Gram form and `K_C` at every parameter:
  `H(S_j θ)[S_j x] = H(θ)[x]`, `Γ(S_j θ)[S_j x] = Γ(θ)[x]`, `K_C(S_j θ)[S_j x] = K_C(θ)[x]`. -/
theorem obs_strata_symmetry (j : Fin 5) :
    (∀ p, fam (shiftT j p) = pairSym j (fam p)) ∧
    (∀ p v, famD (shiftT j p) v = pairSym j (famD p v)) ∧
    (∀ θ h : Param S3 10, inner ℝ (pairSym j θ) (pairSym j h) = inner ℝ θ h) ∧
    (∀ (θ : Param S3 10) a b c, logit .quad (pairSym j θ) a b c = logit .quad θ a b c) ∧
    (∀ (θ : Param S3 10) pr c, margin (pairSym j θ) pr c = margin θ pr c) ∧
    (∀ μ₀ (A : Finset ((S3 × S3) × S3)) (θ x : Param S3 10),
      Hform μ₀ A (pairSym j θ) (pairSym j x) = Hform μ₀ A θ x) ∧
    (∀ μ₀ (A : Finset ((S3 × S3) × S3)) (θ x : Param S3 10),
      Gform μ₀ A (pairSym j θ) (pairSym j x) = Gform μ₀ A θ x) ∧
    (∀ μ₀ C (A : Finset ((S3 × S3) × S3)) (θ x : Param S3 10),
      Qform μ₀ C A (pairSym j θ) (pairSym j x) = Qform μ₀ C A θ x) :=
  ⟨fam_add_pi_div_two j, famD_add_pi_div_two j, inner_nsym (pairSign_sq j),
    logit_nsym (pairSign_sq j), margin_nsym (pairSign_sq j), Hform_nsym (pairSign_sq j),
    Gform_nsym (pairSign_sq j), Qform_nsym (pairSign_sq j)⟩

end O56

end MAIS05
