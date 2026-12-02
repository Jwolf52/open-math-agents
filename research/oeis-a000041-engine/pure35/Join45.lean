import FinMod
import E45Mod
/-! FinMod is the merged proof of R1.H2.R2.H1 (solution renamed). The ratio bound is not needed. -/
open A000041.E45 A000041.E42 A000041.E43 A000041.E44

theorem A000041.H2_of_golden {c : ℕ → ℕ} {K0 g1 : ℕ} {b τ y H B : ℕ → ℕ} {μ : ℕ → ℕ → ℚ}
    (h0 : 0 < K0) (hK : K0 ≤ 2 ^ g1) (hB : A000041.E45.IsBridge c K0) (hO : A000041.E45.CondO K0 b)
    (hT : A000041.E45.ETiny c K0 b B) (hZ : A000041.E45.Size' c K0 (2 ^ g1) b B τ)
    (hD : A000041.E45.Seed c K0 (2 ^ g1) b) (hN : A000041.E45.Numbers' K0 g1 b τ y H μ) :
    OMA.R_oeis_a000041_R1.H2 :=
  A000041.E45.H2_of_seed OMA.finSolution h0 hK hB hO hT hZ hD hN
#print axioms A000041.H2_of_golden
