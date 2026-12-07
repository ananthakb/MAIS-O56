module

public import MAIS05Research.O56Refute.Certificate

/-!
# O56 refutation: the local trap (Theorem 8.11, `thm:A`, of `paper/o56.tex`)

Theorem 8.11 of the paper ("Local trap") says: there is a neighbourhood `U_loc` of the ray
`ℝ_{>0} θ⋆` in `Θ₁₀` with `γ̄ ≤ γ*` on `U_loc`, and equality only on `ℝ_{>0} Φ(small ball around 0)`;
the same holds for `θ⋆ ⊕ 0` at every width `m ≥ 10`. In the paper it rests on the interval-arithmetic
Certified computation 8.10 (`cert:A`, at the penalty `C = 1/100`) and an argument in the text.

Here it is derived in Lean from the **single hypothesis of the main theorem**, the finite statement
`SOSCert` (Certified computation 8.6, `cert:soscert`), through the Lean-proved fact that the
normalized S₃ family is a strict local maximum of `γ̄` modulo itself
(`TrapFamily.strictMaxModulo` for `s3TrapFamily`, at the penalty `C = μ₀`). Certified computation
8.10 is not used. The penalty `C` does not occur in the statement.

* §1 `StrictMaxModulo.localTrap`: the abstract step. A strict local maximum modulo `M`, plus a set
  `S ⊆ M` containing a relative neighbourhood of a point `φs ∈ M`, gives an open cone around the
  ray `ℝ_{>0} φs` on which `γ̄ ≤ γs`, with equality exactly on `ℝ_{>0} S`.
* §2 The passage from the whole family `𝓜 = Φ(ℝ⁷)` to `Φ(small ball)`: `fam_eq_iff` computes the
  fibres of `Φ` exactly (`Φ(p') = Φ(p)` iff `(cos p'_k, sin p'_k) = σ (cos p_k, sin p_k)` for one sign
  `σ = ±1`, i.e. `p' − p ∈ 2πℤ⁷ ∪ (π(1,…,1) + 2πℤ⁷)`; so `Φ` is two-to-one on the torus `ℝ⁷/2πℤ⁷`);
  `fam_near_base` (compactness) shows that points of `𝓜` near `θ⋆` are `Φ(p')` with `p'` small;
  `fam_injOn_ball`: `Φ` is injective on the ball of radius `π/2`.
* §3 `gammaBar_fam`: `γ* = 1/(54√10)`.
* §4 `localTrap_of_SOSCert`, `localTrap_pad_of_SOSCert`: Theorem 8.11 at width 10 and at every width
  `m ≥ 10`, for every radius `ε > 0`, with "equality exactly on" in place of "equality only on";
  `isLocalMax_gammaBar_of_SOSCert`, `isLocalMax_gammaBar_pad_of_SOSCert`: its last sentence.
* §5 `famD_zero_injective`, `finrank_range_famD_zero`: `rank DΦ(0) = 7` (stated in Certified
  computation 8.10, there by interval arithmetic), proved exactly. Not needed for §4.
-/

@[expose] public noncomputable section

open Finset Metric Set Filter Topology Real

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

/-! ## 1. Scale invariance and the abstract local statement -/

section Abstract

variable {G : Type} [Group G] [Fintype G] [Nontrivial G] {m : ℕ}

/-- `γ̄` is invariant under positive scaling (used in Theorem 8.11 and Definition 6.1). -/
lemma gammaBar_smul_of_pos {c : ℝ} (hc : 0 < c) (θ : Param G m) :
    gammaBar (c • θ) = gammaBar θ := by
  unfold gammaBar
  rw [qmin_smul hc.le, norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_pow]
  rcases eq_or_ne ‖θ‖ 0 with h | h
  · simp [h]
  · have : c ^ 3 ≠ 0 := pow_ne_zero _ hc.ne'
    field_simp

/-- The positive cone `ℝ_{>0} · S` (the sets `ℝ_{>0} Φ(·)` of Theorem 8.11). -/
def posCone (S : Set (Param G m)) : Set (Param G m) := {θ | ∃ c : ℝ, 0 < c ∧ ∃ s ∈ S, θ = c • s}

/-- Normalization `θ ↦ θ/‖θ‖` is continuous off `0` (auxiliary for Theorem 8.11). -/
lemma continuousOn_normalize :
    ContinuousOn (fun θ : Param G m ↦ ‖θ‖⁻¹ • θ) {θ | θ ≠ 0} := fun _ hx ↦
  ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hx)).smul
    continuousAt_id).continuousWithinAt

/-- **Abstract local trap.** If `γ̄` has a strict local maximum modulo `M` with value `γs`, `φs ∈ M`
and `S ⊆ M` contains a relative neighbourhood `M ∩ ball φs ρ` of `φs` in `M`, then there is an
open cone `U` containing the ray `ℝ_{>0} φs` on which `γ̄ ≤ γs`, with equality exactly on
`U ∩ ℝ_{>0} S`. (The abstract step of the proof of Theorem 8.11, `thm:A`, of the paper.) -/
theorem StrictMaxModulo.localTrap {M : Set (Param G m)} {γs : ℝ}
    (h : StrictMaxModulo G m M γs) {φs : Param G m} (hφs : φs ∈ M) {S : Set (Param G m)}
    (hSM : S ⊆ M) {ρ : ℝ} (hρ : 0 < ρ) (hloc : M ∩ ball φs ρ ⊆ S) :
    ∃ U : Set (Param G m), IsOpen U ∧ (∀ c : ℝ, 0 < c → c • φs ∈ U) ∧
      (∀ θ ∈ U, ∀ c : ℝ, 0 < c → c • θ ∈ U) ∧ (∀ θ ∈ U, gammaBar θ ≤ γs) ∧
      ∀ θ ∈ U, (gammaBar θ = γs ↔ θ ∈ posCone S) := by
  obtain ⟨-, -, hMs, -, hγM, V, hVo, hMV, hmax⟩ := h
  have hφs1 : ‖φs‖ = 1 := by simpa using hMs hφs
  have hφs0 : φs ≠ 0 := fun h0 ↦ by simp [h0] at hφs1
  set U : Set (Param G m) := {θ | θ ≠ 0} ∩
    (fun θ : Param G m ↦ ‖θ‖⁻¹ • θ) ⁻¹' (V ∩ ball φs ρ) with hU
  have hnorm : ∀ θ : Param G m, ∀ c : ℝ, 0 < c → ‖c • θ‖⁻¹ • (c • θ) = ‖θ‖⁻¹ • θ := by
    intro θ c hc
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul]
    congr 1
    field_simp
  -- the value of `γ̄` on `U` is the value at the normalized point
  have hγU : ∀ θ ∈ U, gammaBar θ = gammaBar (‖θ‖⁻¹ • θ) := fun θ hθ ↦
    (gammaBar_smul_of_pos (inv_pos.2 (norm_pos_iff.2 hθ.1)) θ).symm
  have hkey : ∀ θ ∈ U, ‖θ‖⁻¹ • θ ∉ M → gammaBar θ < γs := fun θ hθ hM ↦ by
    rw [hγU θ hθ]
    exact hmax _ ⟨hθ.2.1, by simpa using norm_normalize hθ.1⟩ hM
  have hkeyM : ∀ θ ∈ U, ‖θ‖⁻¹ • θ ∈ M → gammaBar θ = γs := fun θ hθ hM ↦ by
    rw [hγU θ hθ]; exact hγM _ hM
  refine ⟨U, ?_, fun c hc ↦ ?_, fun θ hθ c hc ↦ ?_, fun θ hθ ↦ ?_, fun θ hθ ↦ ⟨fun heq ↦ ?_, ?_⟩⟩
  · exact continuousOn_normalize.isOpen_inter_preimage (isOpen_ne_fun continuous_id
      continuous_const) (hVo.inter isOpen_ball)
  · have hc0 : c • φs ≠ 0 := smul_ne_zero hc.ne' hφs0
    refine ⟨hc0, ?_⟩
    show ‖c • φs‖⁻¹ • (c • φs) ∈ V ∩ ball φs ρ
    rw [hnorm φs c hc, hφs1, inv_one, one_smul]
    exact ⟨hMV hφs, mem_ball_self hρ⟩
  · refine ⟨smul_ne_zero hc.ne' hθ.1, ?_⟩
    show ‖c • θ‖⁻¹ • (c • θ) ∈ V ∩ ball φs ρ
    rw [hnorm θ c hc]
    exact hθ.2
  · by_cases hM : ‖θ‖⁻¹ • θ ∈ M
    · exact (hkeyM θ hθ hM).le
    · exact (hkey θ hθ hM).le
  · have hM : ‖θ‖⁻¹ • θ ∈ M := by
      by_contra hM
      exact (hkey θ hθ hM).ne heq
    refine ⟨‖θ‖, norm_pos_iff.2 hθ.1, ‖θ‖⁻¹ • θ, hloc ⟨hM, hθ.2.2⟩, ?_⟩
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hθ.1), one_smul]
  · rintro ⟨c, hc, s, hs, rfl⟩
    rw [gammaBar_smul_of_pos hc]
    exact hγM s (hSM hs)

end Abstract

/-! ## 2. The fibre of `Φ` over the base point -/

section Fibre

/-- If `cos a' = σ cos a` and `sin a' = σ sin a`, then `e(a' + c) = σ e(a + c)` (auxiliary for the
fibres of the family of Proposition 4.1). -/
lemma ev_add_of_sign {a a' σ : ℝ} (hc : Real.cos a' = σ * Real.cos a)
    (hs : Real.sin a' = σ * Real.sin a) (c : ℝ) : ev (a' + c) = σ • ev (a + c) := by
  ext i
  fin_cases i <;> simp [ev, Real.cos_add, Real.sin_add, hc, hs] <;> ring

/-- `(σP)ᵀ X (σQ) = Pᵀ X Q` for `σ² = 1` (auxiliary for the fibres of Proposition 4.1's family). -/
lemma bil_smul_smul {σ : ℝ} (hσ : σ ^ 2 = 1) (P Q : Fin 2 → ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ) :
    bil (σ • P) X (σ • Q) = bil P X Q := by
  have : bil (σ • P) X (σ • Q) = σ ^ 2 * bil P X Q := by
    simp only [bil, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]; ring
  rw [this, hσ, one_mul]

/-- **Sign symmetry of `Φ`**: if `(cos p'_k, sin p'_k) = σ (cos p_k, sin p_k)` for every coordinate,
with one sign `σ = ±1`, then `Φ(p') = Φ(p)`. In particular `Φ(p + π(1,…,1)) = Φ(p)`. -/
lemma fam_eq_of_sign {p p' : EuclideanSpace ℝ (Fin 7)} {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hc : ∀ k, Real.cos (p' k) = σ * Real.cos (p k))
    (hs : ∀ k, Real.sin (p' k) = σ * Real.sin (p k)) : fam p' = fam p := by
  have he : ∀ k c, ev (p' k + c) = σ • ev (p k + c) := fun k c ↦ ev_add_of_sign (hc k) (hs k) c
  ext ⟨i, k, g⟩
  simp only [fam_apply, famUVW, pvec, qvec, rvec, he]
  fin_cases k <;> simp [bil_smul_smul hσ]

/-- Schur orthogonality recovers the outer product `P Qᵀ` from the values `Pᵀ ρ(g) Q` (auxiliary
for the fibres of Proposition 4.1's family). -/
lemma sum_rho_mul_bil (P Q : Fin 2 → ℝ) (k l : Fin 2) :
    ∑ g : S3, rho g k l * bil P (rho g) Q = 3 * P k * Q l := by
  have h1 : ∀ g : S3, rho g k l * bil P (rho g) Q
      = ∑ k', ∑ l', P k' * Q l' * (rho g k l * rho g k' l') := by
    intro g
    simp only [bil, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [Finset.sum_comm (γ := S3), ← Finset.mul_sum, rho_schur]
  fin_cases k <;> fin_cases l <;> simp <;> ring

/-- Equal values `Pᵀ ρ(g) Q` for all `g ∈ S₃` give equal outer products `P Qᵀ` (auxiliary for the
fibres of Proposition 4.1's family). -/
lemma outer_eq_of_bil_eq {P Q P' Q' : Fin 2 → ℝ}
    (h : ∀ g : S3, bil P (rho g) Q = bil P' (rho g) Q') (k l : Fin 2) :
    P k * Q l = P' k * Q' l := by
  have := sum_rho_mul_bil P Q k l
  simp only [h, sum_rho_mul_bil] at this
  linarith

/-- The `u`-embedding of neuron `(j, s)` of `Φ(p)` (Proposition 4.1). -/
lemma fam_u (p : EuclideanSpace ℝ (Fin 7)) (j : Fin 5) (s : Fin 2) (g : S3) :
    fam p (pairIdx.symm (j, s), 0, g) = κ * bil (pvec (p 0) j) (rho g) (qvec (p (tIdx j)) s) := by
  simp [fam_apply, famUVW]

/-- The `w`-embedding of neuron `(j, s)` of `Φ(p)` (Proposition 4.1). -/
lemma fam_w (p : EuclideanSpace ℝ (Fin 7)) (j : Fin 5) (s : Fin 2) (g : S3) :
    fam p (pairIdx.symm (j, s), 2, g) = κ * bil (pvec (p 0) j) (rho g) (rvec (p 1) j) := by
  simp [fam_apply, famUVW]

/-- A rank-one matrix determines its unit factors up to one common sign (auxiliary for
`fam_eq_iff`). -/
lemma rank_one_sign {P Q P' Q' : Fin 2 → ℝ} (hP : P 0 ^ 2 + P 1 ^ 2 = 1)
    (hQ' : Q' 0 ^ 2 + Q' 1 ^ 2 = 1) (hP' : P' 0 ^ 2 + P' 1 ^ 2 = 1)
    (h : ∀ k l, P' k * Q' l = P k * Q l) :
    ∃ σ : ℝ, σ ^ 2 = 1 ∧ P' = σ • P ∧ Q' = σ • Q := by
  set σ := P 0 * P' 0 + P 1 * P' 1 with hσdef
  have hQl : ∀ l, σ * Q' l = Q l := fun l ↦ by
    linear_combination P 0 * h 0 l + P 1 * h 1 l + Q l * hP
  have hτ : Q 0 * Q' 0 + Q 1 * Q' 1 = σ := by
    rw [← hQl 0, ← hQl 1]; linear_combination σ * hQ'
  have hPk : ∀ k, P' k = σ * P k := fun k ↦ by
    linear_combination (-P' k) * hQ' + Q' 0 * h k 0 + Q' 1 * h k 1 + P k * hτ
  have hσ : σ ^ 2 = 1 := by
    linear_combination (-σ ^ 2) * hP + hP' - (σ * P 0 + P' 0) * hPk 0
      - (σ * P 1 + P' 1) * hPk 1
  refine ⟨σ, hσ, funext fun k ↦ by simp [hPk k], funext fun l ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination σ * hQl l - Q' l * hσ

/-- A sign is determined by its action on a unit vector (auxiliary for `fam_eq_iff`). -/
lemma sign_unique {σ τ : ℝ} {P : Fin 2 → ℝ} (hP : P 0 ^ 2 + P 1 ^ 2 = 1) (h : σ • P = τ • P) :
    σ = τ := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Pi.smul_apply, smul_eq_mul] at h0 h1
  linear_combination P 0 * h0 + P 1 * h1 - (σ - τ) * hP

/-- **The fibres of the family `Φ` of Proposition 4.1** (used for Theorem 8.11): `Φ(p') = Φ(p)` if
and only if there is one sign `σ = ±1` with `(cos p'_k, sin p'_k) = σ (cos p_k, sin p_k)` for all
seven coordinates, i.e. `p' − p ∈ Λ = 2πℤ⁷ ∪ (π(1,…,1) + 2πℤ⁷)`. So `Φ` is injective modulo `Λ`, and
two-to-one on the torus `ℝ⁷/2πℤ⁷`. -/
theorem fam_eq_iff {p p' : EuclideanSpace ℝ (Fin 7)} :
    fam p' = fam p ↔ ∃ σ : ℝ, σ ^ 2 = 1 ∧
      ∀ k, Real.cos (p' k) = σ * Real.cos (p k) ∧ Real.sin (p' k) = σ * Real.sin (p k) := by
  refine ⟨fun h ↦ ?_, fun ⟨σ, hσ, hk⟩ ↦ fam_eq_of_sign hσ (fun k ↦ (hk k).1) (fun k ↦ (hk k).2)⟩
  have hκ : κ ≠ 0 := κ_pos.ne'
  have hu : ∀ j s k l, pvec (p' 0) j k * qvec (p' (tIdx j)) s l
      = pvec (p 0) j k * qvec (p (tIdx j)) s l := by
    intro j s
    refine outer_eq_of_bil_eq fun g ↦ ?_
    have := congrArg (fun θ : Param S3 10 ↦ θ (pairIdx.symm (j, s), 0, g)) h
    simp only [fam_u] at this
    exact mul_left_cancel₀ hκ this
  have hw : ∀ j k l, pvec (p' 0) j k * rvec (p' 1) j l = pvec (p 0) j k * rvec (p 1) j l := by
    intro j
    refine outer_eq_of_bil_eq fun g ↦ ?_
    have := congrArg (fun θ : Param S3 10 ↦ θ (pairIdx.symm (j, 0), 2, g)) h
    simp only [fam_w] at this
    exact mul_left_cancel₀ hκ this
  have hn : ∀ x : ℝ, ev x 0 ^ 2 + ev x 1 ^ 2 = 1 := ev_norm
  -- the sign from the neuron `(0, 0)`
  obtain ⟨σ, hσ, hP, hQ⟩ := rank_one_sign (hn _) (hn _) (hn _) (hu 0 0)
  have hα : Real.cos (p' 0) = σ * Real.cos (p 0) ∧ Real.sin (p' 0) = σ * Real.sin (p 0) := by
    have h0 := congrFun hP 0
    have h1 := congrFun hP 1
    simp [ev] at h0 h1
    exact ⟨h0, h1⟩
  have hpj : ∀ j, pvec (p' 0) j = σ • pvec (p 0) j := fun j ↦ ev_add_of_sign hα.1 hα.2 _
  -- every other neuron has the same sign
  have ht : ∀ j : Fin 5, Real.cos (p' (tIdx j)) = σ * Real.cos (p (tIdx j)) ∧
      Real.sin (p' (tIdx j)) = σ * Real.sin (p (tIdx j)) := by
    intro j
    obtain ⟨τ, -, hP', hQ'⟩ := rank_one_sign (hn _) (hn _) (hn _) (hu j 0)
    have hτ : τ = σ := sign_unique (hn _) (hP'.symm.trans (hpj j))
    rw [hτ] at hQ'
    have h0 := congrFun hQ' 0
    have h1 := congrFun hQ' 1
    simp [qvec, ev] at h0 h1
    exact ⟨h0, h1⟩
  have hβ : Real.cos (p' 1) = σ * Real.cos (p 1) ∧ Real.sin (p' 1) = σ * Real.sin (p 1) := by
    obtain ⟨τ, -, hP', hR'⟩ := rank_one_sign (hn _) (hn _) (hn _) (hw 0)
    have hτ : τ = σ := sign_unique (hn _) (hP'.symm.trans (hpj 0))
    rw [hτ] at hR'
    have h0 := congrFun hR' 0
    have h1 := congrFun hR' 1
    simp [rvec, ev] at h0 h1
    exact ⟨h0, h1⟩
  refine ⟨σ, hσ, fun k ↦ ?_⟩
  fin_cases k
  exacts [hα, hβ, ht 0, ht 1, ht 2, ht 3, ht 4]

/-- **`Φ` is injective on the ball of radius `π/2` around `0`**, so the sets `Φ(small ball around 0)`
of Theorem 8.11 are injectively parametrized. -/
theorem fam_injOn_ball : Set.InjOn fam (ball 0 (π / 2)) := by
  intro p hp p' hp' h
  obtain ⟨σ, hσ, hk⟩ := fam_eq_iff.1 h.symm
  have hb : ∀ q : EuclideanSpace ℝ (Fin 7), q ∈ ball (0 : EuclideanSpace ℝ (Fin 7)) (π / 2) →
      ∀ k, q k ∈ Set.Ioo (-(π / 2)) (π / 2) := by
    intro q hq k
    have := (PiLp.norm_apply_le q k).trans_lt (mem_ball_zero_iff.1 hq)
    rw [Real.norm_eq_abs] at this
    exact ⟨by linarith [neg_abs_le (q k)], by linarith [le_abs_self (q k)]⟩
  ext k
  have h1 := hb p hp k
  have h2 := hb p' hp' k
  have hc1 := Real.cos_pos_of_mem_Ioo h1
  have hc2 := Real.cos_pos_of_mem_Ioo h2
  have hσ1 : σ = 1 := by
    have hσpos : 0 < σ := by
      by_contra hneg
      have := (hk k).1
      nlinarith
    nlinarith
  simp only [hσ1, one_mul] at hk
  exact (Real.injOn_sin (Set.Ioo_subset_Icc_self h2) (Set.Ioo_subset_Icc_self h1) (hk k).2).symm

/-- **The fibre of `Φ` over the base point `θ⋆ = Φ(0)`** (Theorem 8.11): if `Φ(p) = Φ(0)` then there is a sign
`σ = ±1` with `cos p_k = σ` and `sin p_k = 0` for all seven coordinates, i.e.
`p ∈ 2πℤ⁷ ∪ (π(1,…,1) + 2πℤ⁷)`. -/
theorem fam_fibre_zero {p : EuclideanSpace ℝ (Fin 7)} (h : fam p = fam 0) :
    ∃ σ : ℝ, σ ^ 2 = 1 ∧ ∀ k, Real.cos (p k) = σ ∧ Real.sin (p k) = 0 := by
  obtain ⟨σ, hσ, hk⟩ := fam_eq_iff.1 h
  exact ⟨σ, hσ, fun k ↦ by simpa using hk k⟩

/-- **Points of the family near `θ⋆` come from parameters near `0`** (the step from `𝓜` to
`Φ(small ball around 0)` in Theorem 8.11; a consequence of
`fam_fibre_zero`, periodicity and compactness): for every `ε > 0` there is `δ > 0` such that
`‖Φ(p) − Φ(0)‖ < δ` implies `Φ(p) = Φ(p')` for some `‖p'‖ < ε`. -/
theorem fam_near_base {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p : EuclideanSpace ℝ (Fin 7), dist (fam p) (fam 0) < δ →
      ∃ p' : EuclideanSpace ℝ (Fin 7), ‖p'‖ < ε ∧ fam p' = fam p := by
  set Z : Set (EuclideanSpace ℝ (Fin 7)) :=
    {ω | ∃ σ : ℝ, σ ^ 2 = 1 ∧ ∀ k, Real.cos (ω k) = σ ∧ Real.sin (ω k) = 0} with hZ
  set O : Set (EuclideanSpace ℝ (Fin 7)) := ⋃ ω ∈ Z, ball ω ε with hO
  set B : Set (EuclideanSpace ℝ (Fin 7)) :=
    WithLp.toLp 2 '' Set.pi Set.univ fun _ ↦ Set.Icc 0 (2 * π) with hB
  have hBc : IsCompact B :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  set K := B \ O with hK
  have hKc : IsCompact K := hBc.diff (isOpen_biUnion fun _ _ ↦ isOpen_ball)
  have hfK : fam 0 ∉ fam '' K := by
    rintro ⟨q, ⟨-, hqO⟩, hq⟩
    exact hqO (mem_biUnion (fam_fibre_zero hq) (mem_ball_self hε))
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.isOpen_iff.1 (hKc.image continuous_fam).isClosed.isOpen_compl (fam 0) hfK
  refine ⟨δ, hδ, fun p hp ↦ ?_⟩
  -- reduce `p` modulo `2π` into the box `B`
  set q : EuclideanSpace ℝ (Fin 7) :=
    WithLp.toLp 2 fun k ↦ toIcoMod Real.two_pi_pos 0 (p k) with hq
  have hqB : q ∈ B := ⟨_, fun k _ ↦
    Set.Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 (p k)), rfl⟩
  have hfq : fam q = fam p := by
    refine fam_eq_of_cos_sin (fun k ↦ ?_) (fun k ↦ ?_)
    · simp only [hq, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, Real.cos_sub_int_mul_two_pi]
    · simp only [hq, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, Real.sin_sub_int_mul_two_pi]
  have hqO : q ∈ O := by
    by_contra hqO
    exact hball (by rw [mem_ball, hfq]; exact hp) ⟨q, ⟨hqB, hqO⟩, rfl⟩
  obtain ⟨ω, ⟨σ, hσ, hω⟩, hqω⟩ := mem_iUnion₂.1 hqO
  refine ⟨q - ω, by rwa [← dist_eq_norm, ← mem_ball], ?_⟩
  rw [← hfq]
  refine fam_eq_of_sign hσ (fun k ↦ ?_) (fun k ↦ ?_)
  · simp only [PiLp.sub_apply, Real.cos_sub, (hω k).1, (hω k).2]; ring
  · simp only [PiLp.sub_apply, Real.sin_sub, (hω k).1, (hω k).2]; ring

end Fibre

/-! ## 3. The value `γ*` -/

/-- `γ* = γ̄(Φ(p)) = 1/(54√10)` for every `p` (Proposition 4.1(c); the value `γ*` of Theorem 8.11). -/
theorem gammaBar_fam (p : EuclideanSpace ℝ (Fin 7)) : gammaBar (fam p) = 1 / (54 * √10) := by
  have hq : qmin (fam p) = 1 := qmin_eq_one_of Afam_nonempty Afam_subset
    (fun x hx ↦ margin_fam_of_mem_Afam p hx) fun x hx ↦ by
      by_cases hA : x ∈ Afam
      · exact (margin_fam_of_mem_Afam p hA).ge
      · rw [margin_fam_of_not_mem_Afam p hx hA]; norm_num
  have h90 : √90 = 3 * √10 := by
    rw [show (90 : ℝ) = 3 ^ 2 * 10 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h10 : √10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  rw [gammaBar, hq, norm_fam_eq, mul_pow, κ_cube, h90]
  congr 1
  have : (3 * √10) ^ 3 = 27 * √10 * √10 ^ 2 := by ring
  rw [this, h10]; ring

/-! ## 4. The local trap -/

section Trap

variable {ρ : Type} [Fintype ρ] {Y : Fin 2 × Fin 2 → Matrix ρ ExtIdx ℂ} {ε₀ η δ : ℝ}

/-- The normalized S₃ family is a strict local maximum of `γ̄` modulo itself (Definition 6.1), given
`SOSCert` (`TrapFamily.strictMaxModulo` for `s3TrapFamily`, at the penalty `C = μ₀`; the input of
Theorem 8.9 and here of Theorem 8.11). -/
theorem strictMaxModulo_fam_of_SOSCert (h : SOSCert Y ε₀ η δ) :
    StrictMaxModulo S3 10 ((fun θ ↦ (√90 * κ)⁻¹ • θ) '' range fam) (1 / (√90 * κ) ^ 3) :=
  (s3TrapFamily μ₀_pos μ₀_le_half (S3SOSC_of_S3SOSCN (S3SOSCN_of_SOSCert h))).strictMaxModulo

/-- **Theorem 8.11, common core** of `localTrap_of_SOSCert` and `localTrap_pad_of_SOSCert`, for the
image of the normalized family under a linear isometry `L` (the identity, or padding by zero
neurons as in Proposition 6.4). -/
theorem localTrap_core {m : ℕ} (L : Param S3 10 →ₗᵢ[ℝ] Param S3 m) {γs : ℝ}
    (hS : StrictMaxModulo S3 m (L '' ((fun θ ↦ (√90 * κ)⁻¹ • θ) '' range fam)) γs)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set (Param S3 m), IsOpen U ∧ (∀ c : ℝ, 0 < c → c • L (fam 0) ∈ U) ∧
      (∀ θ ∈ U, ∀ c : ℝ, 0 < c → c • θ ∈ U) ∧
      (∀ θ ∈ U, gammaBar θ ≤ gammaBar (L (fam 0))) ∧
      ∀ θ ∈ U, (gammaBar θ = gammaBar (L (fam 0)) ↔
        ∃ c : ℝ, 0 < c ∧ ∃ p : EuclideanSpace ℝ (Fin 7), ‖p‖ < ε ∧ θ = c • L (fam p)) := by
  set R : ℝ := √90 * κ with hRdef
  have hR : 0 < R := mul_pos (Real.sqrt_pos.2 (by norm_num)) κ_pos
  obtain ⟨d, hd0, hnear⟩ := fam_near_base hε
  set S : Set (Param S3 m) := L '' ((fun θ ↦ R⁻¹ • θ) '' (fam '' ball 0 ε)) with hSdef
  have hφs : L (R⁻¹ • fam 0) ∈ L '' ((fun θ ↦ R⁻¹ • θ) '' range fam) :=
    ⟨_, ⟨_, mem_range_self 0, rfl⟩, rfl⟩
  have hSM : S ⊆ L '' ((fun θ ↦ R⁻¹ • θ) '' range fam) :=
    image_mono (image_mono (image_subset_range _ _))
  have hloc : L '' ((fun θ ↦ R⁻¹ • θ) '' range fam) ∩ ball (L (R⁻¹ • fam 0)) (d / R) ⊆ S := by
    rintro _ ⟨⟨_, ⟨_, ⟨p, rfl⟩, rfl⟩, rfl⟩, hd⟩
    have hd' : dist (fam p) (fam 0) < d := by
      rw [mem_ball, dist_eq_norm, ← map_sub, LinearIsometry.norm_map, ← smul_sub, norm_smul,
        norm_inv, Real.norm_eq_abs, abs_of_pos hR, ← dist_eq_norm, inv_mul_lt_iff₀ hR] at hd
      rwa [mul_div_cancel₀ _ hR.ne'] at hd
    obtain ⟨p', hp', hfp'⟩ := hnear p hd'
    exact ⟨_, ⟨_, ⟨p', mem_ball_zero_iff.2 hp', rfl⟩, rfl⟩, by rw [hfp']⟩
  obtain ⟨U, hUo, hray, hcone, hle, hiff⟩ :=
    hS.localTrap hφs hSM (div_pos hd0 hR) hloc
  have hLs : ∀ (c : ℝ) θ, c • L θ = (c * R) • L (R⁻¹ • θ) := fun c θ ↦ by
    rw [map_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hR.ne', mul_one]
  have hγ : γs = gammaBar (L (fam 0)) := by
    obtain ⟨-, -, -, -, hγM, -⟩ := hS
    rw [← hγM _ hφs, map_smul, gammaBar_smul_of_pos (inv_pos.2 hR)]
  subst hγ
  refine ⟨U, hUo, fun c hc ↦ ?_, hcone, hle, fun θ hθ ↦ (hiff θ hθ).trans ⟨?_, ?_⟩⟩
  · rw [hLs]; exact hray _ (mul_pos hc hR)
  · rintro ⟨c, hc, _, ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    refine ⟨c * R⁻¹, mul_pos hc (inv_pos.2 hR), p, mem_ball_zero_iff.1 hp, ?_⟩
    rw [map_smul, smul_smul]
  · rintro ⟨c, hc, p, hp, rfl⟩
    exact ⟨c * R, mul_pos hc hR, _, ⟨_, ⟨_, ⟨p, mem_ball_zero_iff.2 hp, rfl⟩, rfl⟩, rfl⟩, hLs c _⟩

/-- **Theorem 8.11 (`thm:A`, "Local trap"), width 10, Lean form**, from the finite hypothesis
`SOSCert` (Certified computation 8.6, the single hypothesis of the main Theorem 8.9; Certified
computation 8.10 is not used). For every `ε > 0` there is an open set
`U ⊆ Θ₁₀`, a cone (`ℝ_{>0} U = U`) containing the ray `ℝ_{>0} θ⋆` (`θ⋆ = Φ(0) = fam 0`), such that
`γ̄ ≤ γ* = γ̄(θ⋆)` on `U`, and on `U` equality holds exactly on `ℝ_{>0} Φ(B(0, ε))`.
(`γ* = 1/(54√10)` by `gammaBar_fam`.) -/
theorem localTrap_of_SOSCert (h : SOSCert Y ε₀ η δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set (Param S3 10), IsOpen U ∧ (∀ c : ℝ, 0 < c → c • fam 0 ∈ U) ∧
      (∀ θ ∈ U, ∀ c : ℝ, 0 < c → c • θ ∈ U) ∧
      (∀ θ ∈ U, gammaBar θ ≤ gammaBar (fam 0)) ∧
      ∀ θ ∈ U, (gammaBar θ = gammaBar (fam 0) ↔
        ∃ c : ℝ, 0 < c ∧ ∃ p : EuclideanSpace ℝ (Fin 7), ‖p‖ < ε ∧ θ = c • fam p) := by
  have hS := strictMaxModulo_fam_of_SOSCert h
  rw [← Set.image_id ((fun θ ↦ (√90 * κ)⁻¹ • θ) '' range fam), ← LinearIsometry.coe_id
    (R := ℝ) (E := Param S3 10)] at hS
  simpa only [LinearIsometry.id_apply] using localTrap_core LinearIsometry.id hS hε

/-- **Theorem 8.11 (`thm:A`, "Local trap"), every width `m ≥ 10`, Lean form**, from `SOSCert`: the
same statement for `θ⋆ ⊕ 0 = padParam hm (fam 0)`, with equality on `U` exactly on
`ℝ_{>0} (Φ(B(0, ε)) ⊕ 0)`. Obtained from `StrictMaxModulo.pad` (Proposition 6.4). -/
theorem localTrap_pad_of_SOSCert (h : SOSCert Y ε₀ η δ) {m : ℕ} (hm : 10 ≤ m) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ U : Set (Param S3 m), IsOpen U ∧ (∀ c : ℝ, 0 < c → c • padParam hm (fam 0) ∈ U) ∧
      (∀ θ ∈ U, ∀ c : ℝ, 0 < c → c • θ ∈ U) ∧
      (∀ θ ∈ U, gammaBar θ ≤ gammaBar (fam 0)) ∧
      ∀ θ ∈ U, (gammaBar θ = gammaBar (fam 0) ↔
        ∃ c : ℝ, 0 < c ∧ ∃ p : EuclideanSpace ℝ (Fin 7), ‖p‖ < ε ∧
          θ = c • padParam hm (fam p)) := by
  simpa only [gammaBar_padParam] using
    localTrap_core (padParam hm) ((strictMaxModulo_fam_of_SOSCert h).pad hm) hε

/-- **Theorem 8.11 (`thm:A`), last sentence, width 10**: given `SOSCert`, `θ⋆ = Φ(0)` is a local
maximum of `γ̄` in the full parameter space `Θ₁₀`. (Strictness modulo the family is
`localTrap_of_SOSCert`; `θ⋆` is a KKT point by `kkt_fam` and has `b_sgn = 0` by
`classWeight_fam_sgn`.) -/
theorem isLocalMax_gammaBar_of_SOSCert (h : SOSCert Y ε₀ η δ) : IsLocalMax gammaBar (fam 0) := by
  obtain ⟨U, hUo, hray, -, hle, -⟩ := localTrap_of_SOSCert h one_pos
  have h1 : fam 0 ∈ U := by simpa using hray 1 one_pos
  exact Filter.mem_of_superset (hUo.mem_nhds h1) fun θ hθ ↦ hle θ hθ

/-- **Theorem 8.11 (`thm:A`), last sentence, width `m ≥ 10`**: given `SOSCert`, `θ⋆ ⊕ 0` is a local
maximum of `γ̄` in `Θ_m`. -/
theorem isLocalMax_gammaBar_pad_of_SOSCert (h : SOSCert Y ε₀ η δ) {m : ℕ} (hm : 10 ≤ m) :
    IsLocalMax gammaBar (padParam hm (fam 0)) := by
  obtain ⟨U, hUo, hray, -, hle, -⟩ := localTrap_pad_of_SOSCert h hm one_pos
  have h1 : padParam hm (fam 0) ∈ U := by simpa using hray 1 one_pos
  refine Filter.mem_of_superset (hUo.mem_nhds h1) fun θ hθ ↦ ?_
  show gammaBar θ ≤ gammaBar (padParam hm (fam 0))
  rw [gammaBar_padParam]; exact hle θ hθ

end Trap

/-! ## 5. The rank of `DΦ(0)` -/

section Rank

/-- Directional derivatives of the coordinates of `Φ` at `0` (auxiliary for `rank DΦ(0) = 7`,
Certified computation 8.10). -/
lemma hasDerivAt_fam_line (v : EuclideanSpace ℝ (Fin 7)) (x : Fin 10 × Fin 3 × S3) :
    HasDerivAt (fun t : ℝ ↦ fam (t • v) x) (famD 0 v x) 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have h2 : HasFDerivAt fam (famD 0) ((0 : ℝ) • v) := by rw [zero_smul]; exact hasFDerivAt_famD 0
  exact (EuclideanSpace.proj x).hasFDerivAt.comp_hasDerivAt 0 (h2.comp_hasDerivAt 0 h1)

/-- The derivative of `t ↦ e(ta + c)` at `0` (auxiliary for `rank DΦ(0) = 7`). -/
lemma hasDerivAt_ev_line (a c : ℝ) (k : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ ev (t * a + c) k) (a * ev (c + π / 2) k) 0 := by
  have hl : HasDerivAt (fun t : ℝ ↦ t * a + c) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).add_const c
  fin_cases k
  · simpa [ev, Real.cos_add_pi_div_two, mul_comm] using hl.cos
  · simpa [ev, Real.sin_add_pi_div_two, mul_comm] using hl.sin

/-- The derivative of an entry of `e(ta + c) e(tb + d)ᵀ` at `0` (auxiliary for `rank DΦ(0) = 7`). -/
lemma hasDerivAt_outer_line (a b c d : ℝ) (k l : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ ev (t * a + c) k * ev (t * b + d) l)
      (a * ev (c + π / 2) k * ev d l + ev c k * (b * ev (d + π / 2) l)) 0 := by
  have := (hasDerivAt_ev_line a c k).fun_mul (hasDerivAt_ev_line b d l)
  simpa using this

/-- If `DΦ(0)v = 0`, the derivative of the outer product of each pair of a neuron vanishes
(auxiliary for `rank DΦ(0) = 7`, Certified computation 8.10). -/
lemma outer_deriv_eq_zero {v : EuclideanSpace ℝ (Fin 7)} (hv : famD 0 v = 0)
    (i : Fin 10) (comp : Fin 3) {a b c d : ℝ} (k l : Fin 2)
    (hform : ∀ t : ℝ, ∀ g, fam (t • v) (i, comp, g)
      = κ * bil (ev (t * a + c)) (rho g) (ev (t * b + d))) :
    a * ev (c + π / 2) k * ev d l + ev c k * (b * ev (d + π / 2) l) = 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ ∑ g : S3, rho g k l * fam (t • v) (i, comp, g)) 0 0 := by
    have := HasDerivAt.fun_sum (u := Finset.univ) fun g _ ↦
      (hasDerivAt_fam_line v (i, comp, g)).const_mul (rho g k l)
    simpa [hv] using this
  have h2 : (fun t : ℝ ↦ ∑ g : S3, rho g k l * fam (t • v) (i, comp, g))
      = fun t ↦ (3 * κ) * (ev (t * a + c) k * ev (t * b + d) l) := by
    funext t
    simp only [hform]
    have := sum_rho_mul_bil (ev (t * a + c)) (ev (t * b + d)) k l
    calc ∑ g : S3, rho g k l * (κ * bil (ev (t * a + c)) (rho g) (ev (t * b + d)))
        = κ * ∑ g : S3, rho g k l * bil (ev (t * a + c)) (rho g) (ev (t * b + d)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by rw [this]; ring
  rw [h2] at h1
  have h3 := (hasDerivAt_outer_line a b c d k l).const_mul (3 * κ)
  have := h1.unique h3
  have hκ : (3 * κ) ≠ 0 := by have := κ_pos; positivity
  exact (mul_eq_zero.1 this.symm).resolve_left hκ

/-- **`rank DΦ(0) = 7`**: the derivative of the family map at `0` is injective. (Stated in Certified
computation 8.10, `cert:A`, there by interval arithmetic, `λ_min(TᵀT) ≥ 4.1039`, and used in the
paper's proof of Theorem 8.11 for "embedded manifold"; here proved exactly. Not needed for the Lean
form of Theorem 8.11.) -/
theorem famD_zero_injective : Function.Injective (famD 0) := by
  refine (injective_iff_map_eq_zero (famD 0)).2 fun v hv ↦ ?_
  have hu : ∀ (j : Fin 5) (s : Fin 2) (t : ℝ) (g : S3),
      fam (t • v) (pairIdx.symm (j, s), 0, g) = κ * bil (ev (t * v 0 + (j : ℕ) * π / 5)) (rho g)
        (ev (t * v (tIdx j) + (s : ℕ) * π / 2)) := by
    intro j s t g
    rw [fam_u]; simp only [pvec, qvec, PiLp.smul_apply, smul_eq_mul]
  have hw : ∀ (j : Fin 5) (t : ℝ) (g : S3),
      fam (t • v) (pairIdx.symm (j, 0), 2, g) = κ * bil (ev (t * v 0 + (j : ℕ) * π / 5)) (rho g)
        (ev (t * v 1 + 3 * (j : ℕ) * π / 5)) := by
    intro j t g
    rw [fam_w]; simp only [pvec, rvec, PiLp.smul_apply, smul_eq_mul]
  have E1 := outer_deriv_eq_zero hv _ 0 1 1 (hu 0 1)
  have E2 := outer_deriv_eq_zero hv _ 0 0 0 (hu 0 1)
  have E3 := outer_deriv_eq_zero hv _ 2 0 1 (hw 0)
  have E4 : ∀ j : Fin 5, _ := fun j ↦ outer_deriv_eq_zero hv _ 0 1 1 (hu j 0)
  simp [ev] at E1 E2 E3 E4
  have ht : ∀ j : Fin 5, v (tIdx j) = 0 := by
    intro j
    by_cases h0 : j = 0
    · subst h0; exact E2
    · have h1 : (1 : ℝ) ≤ ((j : ℕ) : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h ↦ h0 (Fin.ext h)
      have h2 : ((j : ℕ) : ℝ) < 5 := by exact_mod_cast j.isLt
      have hπ := Real.pi_pos
      refine (E4 j).resolve_left (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi ?_ ?_))
      · exact div_pos (mul_pos (by linarith) hπ) (by norm_num)
      · rw [div_lt_iff₀ (by norm_num)]; nlinarith
  ext k
  fin_cases k
  exacts [E1, E3, ht 0, ht 1, ht 2, ht 3, ht 4]

/-- **`rank DΦ(0) = 7`** (Certified computation 8.10), as a dimension count. -/
theorem finrank_range_famD_zero : Module.finrank ℝ (LinearMap.range (famD 0).toLinearMap) = 7 := by
  rw [LinearMap.finrank_range_of_inj famD_zero_injective, finrank_euclideanSpace_fin]

end Rank

end O56

end MAIS05
