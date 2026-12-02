import RatioMod
import FinMod
import E43Mod
/-! RatioMod and FinMod are the merged proofs of R1.H2.R1.H2 and R1.H2.R2.H1 (solutions renamed). -/
open A000041.E43 A000041.E40
theorem A000041.H2_of_parts {c : ℕ → ℕ} {K0 K1 : ℕ} {b τ y H A B : ℕ → ℕ} {μ : ℕ → ℕ → ℚ}
    (h0 : 0 < K0) (hB : IsBridge c K0) (hO : CondO K0 b) (hS : EStart c K0 K1 A)
    (hT : ETiny c K0 b B) (hZ : Size K0 K1 A B τ) (hN : Numbers K0 b τ y H μ) :
    OMA.R_oeis_a000041_R1.H2 :=
  H2_of_choice OMA.finSolution OMA.ratioSolution (choice_of_parts h0 hB hO hS hT hZ hN)
#print axioms A000041.H2_of_parts
