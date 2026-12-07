import MAIS05Research
/-! The statements judged by `lake comparator` (with proofs). -/
open MAIS05 MAIS05.O56

/-- Conjecture 5.6 (O56) is false, given the finite hypothesis `SOSCert`. -/
theorem challenge_not_O56 {ρ : Type} [Fintype ρ] {Y : Fin 2 × Fin 2 → Matrix ρ ExtIdx ℂ}
    {ε₀ η δ : ℝ} (h : SOSCert Y ε₀ η δ) : ¬ O56 :=
  not_O56_of_SOSCert h

/-- Width by width. -/
theorem challenge_not_O56At {ρ : Type} [Fintype ρ] {Y : Fin 2 × Fin 2 → Matrix ρ ExtIdx ℂ}
    {ε₀ η δ : ℝ} (h : SOSCert Y ε₀ η δ) {m : ℕ} (hm : 10 ≤ m) (τ : ℝ) : ¬ O56At m τ :=
  not_O56At_of_SOSCert h hm τ

/-- Theorem 8.7 with the certified witnesses: the uniform bound with m₀ = 0.2304. -/
theorem challenge_uniform_bound {ρ : Type} [Fintype ρ] {Y : Fin 2 × Fin 2 → Matrix ρ ExtIdx ℂ}
    (h : SOSCert Y (8304637712871195 / 2 ^ 55) (5142 / 10 ^ 15) (1897 / 10 ^ 33)) :
    S3SOSCNBound μ₀ (2304 / 10000) :=
  uniform_bound_of_SOSCert h
