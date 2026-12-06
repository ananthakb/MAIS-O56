module

public import MAIS05Research.PolyNull

/-!
# Spectral weights: scale invariance and continuity

* `classWeight_smul`: `b_{[ρ]}(sθ) = b_{[ρ]}(θ)` for `s > 0` (the logits are cubic, and `β` is a
  normalized correlation);
* `continuousAt_classWeight`: `θ ↦ b_{[ρ]}(θ)` is continuous at every `θ` with `ℓ̃(θ) ≠ 0`;
* `keySet_eq_iff`: `K_ε(θ) = S` iff, for each class `T ∈ 𝓡(G)`, `T ∈ S ↔ ε ≤ b_T(θ)`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped ComplexConjugate

namespace MAIS05

variable {G : Type} [Group G] [Fintype G] {m : ℕ}

omit [Group G] in
lemma l2inner_real_smul (r : ℝ) (F : G × G × G → ℝ) (H : G × G × G → ℂ) :
    l2inner (fun x ↦ ((r * F x : ℝ) : ℂ)) H = (r : ℂ) * l2inner (fun x ↦ (F x : ℂ)) H := by
  simp only [l2inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  push_cast; ring

omit [Group G] in
lemma l2norm_real_smul {r : ℝ} (hr : 0 ≤ r) (F : G × G × G → ℝ) :
    l2norm (fun x ↦ ((r * F x : ℝ) : ℂ)) = r * l2norm (fun x ↦ (F x : ℂ)) := by
  simp only [l2norm, Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_pow, ← Finset.mul_sum,
    Real.sqrt_mul (sq_nonneg _), sq_abs, Real.sqrt_sq hr]

omit [Group G] in
lemma l2norm_eq_zero {F : G × G × G → ℝ} (h : l2norm (fun x ↦ (F x : ℂ)) = 0) : F = 0 := by
  simp only [l2norm, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  rw [Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h
  funext x
  exact pow_eq_zero_iff two_ne_zero |>.1 (h x (Finset.mem_univ x))

lemma beta_smul {s : ℝ} (hs : 0 < s) (θ : Param G m) (χ : G → ℂ) :
    beta .quad (s • θ) χ = beta .quad θ χ := by
  have hs3 : 0 < s ^ 3 := pow_pos hs 3
  unfold beta
  rw [centeredLogit_smul]
  by_cases h : centeredLogit .quad θ = 0
  · simp [h]
  · have h' : s ^ 3 • centeredLogit .quad θ ≠ 0 := smul_ne_zero hs3.ne' h
    rw [ite_eq_right h', ite_eq_right h]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [l2inner_real_smul, l2norm_real_smul hs3.le, mul_assoc, Complex.ofReal_mul,
      mul_div_mul_left _ _ (by exact_mod_cast hs3.ne')]

lemma classWeight_smul {s : ℝ} (hs : 0 < s) (θ : Param G m) (T : Set (G → ℂ)) :
    classWeight .quad (s • θ) T = classWeight .quad θ T := by
  simp only [classWeight, beta_smul hs]

lemma continuousAt_beta {θ : Param G m} (hθ : centeredLogit .quad θ ≠ 0) (χ : G → ℂ) :
    ContinuousAt (fun θ' : Param G m ↦ beta .quad θ' χ) θ := by
  have hc := continuous_centeredLogit (G := G) .quad m
  have hev : ∀ᶠ θ' in 𝓝 θ, centeredLogit .quad θ' ≠ 0 :=
    hc.continuousAt.eventually_ne hθ
  have hnum : Continuous fun θ' : Param G m ↦
      l2inner (fun x ↦ (centeredLogit .quad θ' x : ℂ)) (psi χ) := by
    unfold l2inner
    refine continuous_finsetSum _ fun x _ ↦ ?_
    exact (Complex.continuous_ofReal.comp ((continuous_apply x).comp hc)).mul continuous_const
  have hden : Continuous fun θ' : Param G m ↦ l2norm (fun x ↦ (centeredLogit .quad θ' x : ℂ)) := by
    unfold l2norm
    refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun x _ ↦ ?_)
    exact ((Complex.continuous_ofReal.comp ((continuous_apply x).comp hc)).norm).pow 2
  have hform : ContinuousAt (fun θ' : Param G m ↦
      l2inner (fun x ↦ (centeredLogit .quad θ' x : ℂ)) (psi χ) /
        ((l2norm (fun x ↦ (centeredLogit .quad θ' x : ℂ)) * l2norm (psi χ) : ℝ) : ℂ)) θ := ?_
  · exact hform.congr_of_eventuallyEq (hev.mono fun θ' h ↦ by simp only [beta, ite_eq_right h])
  by_cases hψ : l2norm (psi χ) = 0
  · simp only [hψ, mul_zero, Complex.ofReal_zero, div_zero]
    exact continuousAt_const
  · refine hnum.continuousAt.div ?_ ?_
    · exact (Complex.continuous_ofReal.comp (hden.mul continuous_const)).continuousAt
    · have : l2norm (fun x ↦ (centeredLogit .quad θ x : ℂ)) ≠ 0 := fun h ↦
        hθ (l2norm_eq_zero h)
      exact_mod_cast mul_ne_zero this hψ

lemma continuousAt_classWeight {θ : Param G m} (hθ : centeredLogit .quad θ ≠ 0)
    {T : Set (G → ℂ)} (hT : T.Finite) :
    ContinuousAt (fun θ' : Param G m ↦ classWeight .quad θ' T) θ := by
  simp only [classWeight, finsum_mem_eq_finite_toFinset_sum _ hT]
  refine Real.continuous_sqrt.continuousAt.comp ?_
  refine tendsto_finsetSum _ fun χ _ ↦ ?_
  exact ((continuousAt_beta hθ χ).norm.pow 2)

/-- If rescaled parameters `c(t) θ(t)` (`c > 0`) converge to `Λ` with `ℓ̃(Λ) ≠ 0`, the class
weights of `θ(t)` converge to those of `Λ`. -/
lemma tendsto_classWeight_of_tendsto_smul {γ : ℝ → Param G m} {c : ℝ → ℝ} (hc : ∀ t, 0 < c t)
    {Λ : Param G m} (hΛ : centeredLogit .quad Λ ≠ 0)
    (h : Tendsto (fun t ↦ c t • γ t) atTop (𝓝 Λ)) {T : Set (G → ℂ)} (hT : T.Finite) :
    Tendsto (fun t ↦ classWeight .quad (γ t) T) atTop (𝓝 (classWeight .quad Λ T)) := by
  have := (continuousAt_classWeight hΛ hT).tendsto.comp h
  refine this.congr fun t ↦ ?_
  simp only [Function.comp, classWeight_smul (hc t)]

lemma keySet_eq_iff (σ : Activation) (θ : Param G m) (ε : ℝ) {S : Set (Set (G → ℂ))}
    (hS : S ⊆ RG G) :
    keySet σ θ ε = S ↔ ∀ T ∈ RG G, (T ∈ S ↔ ε ≤ classWeight σ θ T) := by
  constructor
  · rintro rfl T hT
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hT, h⟩⟩
  · intro h
    ext T
    exact ⟨fun hT ↦ (h T hT.1).2 hT.2, fun hT ↦ ⟨hS hT, (h T (hS hT)).1 hT⟩⟩

end MAIS05
