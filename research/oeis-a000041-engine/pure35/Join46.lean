import FinMod
import E46Mod
/-! H2 from the allowed-set form of the golden-block theorem (E46). -/
open A000041.E46

theorem A000041.H2_of_allowed [Fam] {c : ℕ → ℕ} {K0 g1 : ℕ} {b τ y H B : ℕ → ℕ} {μ : ℕ → ℕ → ℚ}
    (h0 : 0 < K0) (hK : K0 ≤ 2 ^ g1) (hB : IsBridge c K0) (hO : CondO K0 b)
    (hT : ETiny c K0 b B) (hZ : Size' c K0 (2 ^ g1) b B τ)
    (hD : Seed c K0 (2 ^ g1) b) (hN : Numbers' K0 g1 b τ y H μ) :
    OMA.R_oeis_a000041_R1.H2 :=
  H2_of_seed OMA.finSolution h0 hK hB hO hT hZ hD hN
#print axioms A000041.H2_of_allowed
