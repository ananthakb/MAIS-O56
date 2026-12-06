module

public import MAIS05.Exclusive

/-!
# MAIS-A5: the remaining observables (spectral count, purity, multiplicity)

* `def:keyset`, last clause: the **spectral count** `N_δ(θ)`, the smallest cardinality of a set
  `S ⊆ 𝓡(G)` carrying a `(1 − δ)` fraction of the spectral mass `∑_{[ρ]} b_{[ρ]}(θ)²`.
* §2.1: the **isotypic projection** `P_ρ` (convolution with the central idempotent
  `z_ρ = (d_ρ/|G|) ∑_g conj(χ_ρ(g)) g`), and `Π_{[ρ]} = ∑_{ρ' ∈ [ρ]} P_{ρ'}`.
* `def:purity`: centered vectors `x°`, the **centered energy** `E_i(θ)`, **`(δ, [ρ])`-purity** (with the
  dead-neuron convention), and the **multiplicity** `ν_{[ρ], δ}(θ)`.
* The normalized parameter `θ / ‖θ‖`, used by the alignment problems O59, O60, O92.

Convolution convention: for `z, f : G → ℂ` viewed as `∑ z(g) g` and `∑ f(h) h` in `ℂ[G]`,
`(z * f)(x) = ∑_g z(g) f(g⁻¹ x)`. Since `z_ρ` is central, the side does not matter.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped ComplexConjugate ENNReal

namespace MAIS05

variable {G : Type} [Group G] [Fintype G]

/-! ## Spectral count (`def:keyset`) -/

/-- The set of sizes of sets `S ⊆ 𝓡(G)` carrying a `(1 − δ)` fraction of the spectral mass. -/
def spectralCountSet (σ : Activation) {m : ℕ} (θ : Param G m) (δ : ℝ) : Set ℕ :=
  {k | ∃ S ⊆ RG G, S.ncard = k ∧
    (1 - δ) * ∑ᶠ T ∈ RG G, classWeight σ θ T ^ 2 ≤ ∑ᶠ T ∈ S, classWeight σ θ T ^ 2}

/-- The **spectral count** `N_δ(θ)` of `def:keyset`: the smallest cardinality of a set
`S ⊆ 𝓡(G)` with `∑_{[ρ] ∈ S} b_{[ρ]}² ≥ (1 − δ) ∑_{[ρ] ∈ 𝓡(G)} b_{[ρ]}²`. (For `δ ∈ (0, 1)`, as in the
source, `S = 𝓡(G)` qualifies, so the infimum is attained: `spectralCount_mem`.) -/
def spectralCount (σ : Activation) {m : ℕ} (θ : Param G m) (δ : ℝ) : ℕ :=
  sInf (spectralCountSet σ θ δ)

/-! ## Isotypic projections (§2.1) -/

/-- The isotypic projection `P_ρ f = z_ρ * f`, `z_ρ = (d_ρ/|G|) ∑_g conj(χ_ρ(g)) g`, written with the
character (`d_ρ = χ_ρ(1)`): `(P_ρ f)(x) = (χ(1)/|G|) ∑_g conj(χ(g)) f(g⁻¹ x)`. -/
def isotypicProj (χ : G → ℂ) (f : G → ℂ) : G → ℂ :=
  fun x ↦ (χ 1 / Fintype.card G) * ∑ g, conj (χ g) * f (g⁻¹ * x)

/-- `Π_{[ρ]} = ∑_{ρ' ∈ [ρ]} P_{ρ'}` for a class `T = {χ, χ̄}` (a sum over the *set*, so a real character
is counted once). -/
def classProj (T : Set (G → ℂ)) (f : G → ℂ) : G → ℂ :=
  ∑ᶠ χ ∈ T, isotypicProj χ f

/-- The squared `ℓ²` norm on `ℂ^G`. -/
def vecNormSq (f : G → ℂ) : ℝ := ∑ g, ‖f g‖ ^ 2

/-! ## Purity and multiplicity (`def:purity`) -/

/-- `x° = x − (mean of x)`. -/
def centerVec (x : G → ℝ) : G → ℝ := fun g ↦ x g - (1 / (Fintype.card G : ℝ)) * ∑ h, x h

/-- `x°` as a complex vector. -/
def centerVecC (x : G → ℝ) : G → ℂ := fun g ↦ (centerVec x g : ℂ)

/-- The **centered energy** `E_i(θ) = ‖u_i°‖² + ‖v_i°‖² + ‖w_i°‖²`. -/
def centeredEnergy {m : ℕ} (θ : Param G m) (i : Fin m) : ℝ :=
  vecNormSq (centerVecC (u θ i)) + vecNormSq (centerVecC (v θ i)) + vecNormSq (centerVecC (w θ i))

/-- The energy of neuron `i` in the class `[ρ]`:
`‖Π_{[ρ]} u_i°‖² + ‖Π_{[ρ]} v_i°‖² + ‖Π_{[ρ]} w_i°‖²`. -/
def classEnergy {m : ℕ} (θ : Param G m) (i : Fin m) (T : Set (G → ℂ)) : ℝ :=
  vecNormSq (classProj T (centerVecC (u θ i))) + vecNormSq (classProj T (centerVecC (v θ i))) +
    vecNormSq (classProj T (centerVecC (w θ i)))

/-- **`(δ, [ρ])`-purity** of neuron `i` (`def:purity`): `E_i(θ) > 0` and the class carries a `(1 − δ)`
fraction of the centered energy. A dead neuron (`E_i = 0`) is pure for no class. -/
def IsPure {m : ℕ} (θ : Param G m) (i : Fin m) (δ : ℝ) (T : Set (G → ℂ)) : Prop :=
  0 < centeredEnergy θ i ∧ (1 - δ) * centeredEnergy θ i ≤ classEnergy θ i T

open scoped Classical in
/-- The **multiplicity** `ν_{[ρ], δ}(θ) = (1/m) #{i | neuron i is (δ, [ρ])-pure}`. -/
def multiplicity {m : ℕ} (θ : Param G m) (T : Set (G → ℂ)) (δ : ℝ) : ℝ :=
  ((Finset.univ.filter fun i ↦ IsPure θ i δ T).card : ℝ) / m

/-- The normalized parameter `θ / ‖θ‖` (`0` at `θ = 0`). -/
def normalize {m : ℕ} (θ : Param G m) : Param G m := ‖θ‖⁻¹ • θ

/-- Neuron `i` of trajectory `t ↦ Φ t θ₀` **aligns** with the class `T`: the normalized parameter
converges, and neuron `i` of the limit is `(δ, T)`-pure for every `δ > 0`. -/
def AlignsTo {m : ℕ} (Φ : ℝ → Param G m → Param G m) (θ₀ : Param G m) (i : Fin m)
    (T : Set (G → ℂ)) : Prop :=
  ∃ L, Tendsto (fun t ↦ normalize (Φ t θ₀)) atTop (𝓝 L) ∧ ∀ δ > 0, IsPure L i δ T

/-! ## Sanity lemmas -/

/-- For `δ ≥ 0`, the whole of `𝓡(G)` carries the required mass, so the infimum is attained. -/
lemma ncard_RG_mem_spectralCountSet (σ : Activation) {m : ℕ} (θ : Param G m) {δ : ℝ}
    (hδ : 0 ≤ δ) : (RG G).ncard ∈ spectralCountSet σ θ δ := by
  refine ⟨RG G, subset_rfl, rfl, ?_⟩
  have h0 : 0 ≤ ∑ᶠ T ∈ RG G, classWeight σ θ T ^ 2 :=
    finsum_mem_induction (fun x ↦ 0 ≤ x) le_rfl (fun _ _ ↦ add_nonneg) fun _ _ ↦ sq_nonneg _
  nlinarith

lemma spectralCount_mem (σ : Activation) {m : ℕ} (θ : Param G m) {δ : ℝ} (hδ : 0 ≤ δ) :
    spectralCount σ θ δ ∈ spectralCountSet σ θ δ :=
  Nat.sInf_mem ⟨_, ncard_RG_mem_spectralCountSet σ θ hδ⟩

/-- `N_δ ≤ |𝓡(G)|`. -/
lemma spectralCount_le (σ : Activation) {m : ℕ} (θ : Param G m) {δ : ℝ} (hδ : 0 ≤ δ) :
    spectralCount σ θ δ ≤ (RG G).ncard :=
  Nat.sInf_le (ncard_RG_mem_spectralCountSet σ θ hδ)

/-- At `θ = 0` there is no spectral mass, so `N_δ(0) = 0`. -/
lemma spectralCount_zero (σ : Activation) {m : ℕ} (δ : ℝ) :
    spectralCount σ (0 : Param G m) δ = 0 := by
  refine Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨∅, empty_subset _, ncard_empty _, ?_⟩)
  simp

/-- Normalization check: for the trivial character, `P_1 f` is the mean of `f`. -/
lemma isotypicProj_one (f : G → ℂ) (x : G) :
    isotypicProj (1 : G → ℂ) f x = (1 / Fintype.card G) * ∑ g, f g := by
  simp only [isotypicProj, Pi.one_apply, map_one, one_mul, one_div]
  congr 1
  exact Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight x)) _ _ fun g ↦ rfl

/-- Dead neurons are pure for no class (`def:purity`). -/
lemma not_isPure_of_centeredEnergy_eq_zero {m : ℕ} {θ : Param G m} {i : Fin m}
    (h : centeredEnergy θ i = 0) (δ : ℝ) (T : Set (G → ℂ)) : ¬ IsPure θ i δ T :=
  fun hp ↦ hp.1.ne' h

lemma multiplicity_nonneg {m : ℕ} (θ : Param G m) (T : Set (G → ℂ)) (δ : ℝ) :
    0 ≤ multiplicity θ T δ := by
  unfold multiplicity; positivity

lemma multiplicity_le_one {m : ℕ} (θ : Param G m) (T : Set (G → ℂ)) (δ : ℝ) :
    multiplicity θ T δ ≤ 1 := by
  classical
  unfold multiplicity
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rw [div_le_one (by exact_mod_cast hm)]
  exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_fin m).le

omit [Group G] in
/-- The centered energy is nonnegative. -/
lemma centeredEnergy_nonneg {m : ℕ} (θ : Param G m) (i : Fin m) : 0 ≤ centeredEnergy θ i := by
  unfold centeredEnergy vecNormSq; positivity

end MAIS05
