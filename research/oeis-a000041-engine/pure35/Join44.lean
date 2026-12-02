import RatioMod
import FinMod
import E44Mod
/-! RatioMod and FinMod are the merged proofs of R1.H2.R1.H2 and R1.H2.R2.H1 (solutions renamed). -/
open A000041.E44 A000041.E40
theorem A000041.H2_of_seed {c : ℕ → ℕ} {K0 g1 : ℕ} {b τ y H B : ℕ → ℕ} {μ : ℕ → ℕ → ℚ}
    (h0 : 0 < K0) (hK : K0 ≤ 2 ^ g1) (hB : IsBridge c K0) (hO : CondO K0 b)
    (hT : ETiny c K0 b B) (hZ : Size' c K0 (2 ^ g1) b B τ) (hD : Seed c K0 (2 ^ g1) b)
    (hN : Numbers' K0 g1 b τ y H μ) : OMA.R_oeis_a000041_R1.H2 :=
  H2_of_choice OMA.finSolution OMA.ratioSolution (choice_of_parts h0 hK hB hO hT hZ hD hN)
#print axioms A000041.H2_of_seed
