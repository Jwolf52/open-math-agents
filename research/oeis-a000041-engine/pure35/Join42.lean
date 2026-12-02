import RatioMod
import FinMod
import E42Mod
/-! RatioMod and FinMod are the merged proofs of R1.H2.R1.H2 and R1.H2.R2.H1 (solutions renamed). -/
open A000041.E42 A000041.E40
theorem A000041.H2_of_conditions {K0 : ℕ} {b τ y H : ℕ → ℕ} {μ : ℕ → ℕ → ℚ} (h0 : 0 < K0)
    (hB : Bridge K0) (hO : CondO K0 b) (hE : CondE K0 b τ) (hN : Numbers K0 b τ y H μ) :
    OMA.R_oeis_a000041_R1.H2 :=
  H2_of_choice OMA.finSolution OMA.ratioSolution (choice_of_conditions h0 hB hO hE hN)
#print axioms A000041.H2_of_conditions
