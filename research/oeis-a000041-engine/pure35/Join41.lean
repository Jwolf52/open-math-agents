import RatioMod
import FinMod
import E41Mod
/-! RatioMod and FinMod are the merged proofs of R1.H2.R1.H2 and R1.H2.R2.H1 (solutions renamed). -/
open A000041.E41 A000041.E40
theorem A000041.H2_of_LargeSum (h : LargeSum) : OMA.R_oeis_a000041_R1.H2 :=
  H2_of_largeSum OMA.finSolution OMA.ratioSolution h
theorem A000041.ladder : (Chain → ∀ t, Gadgets t) ∧ ((∀ t, total 2266 ≤ t → Gadgets t) → LargeSum) :=
  ⟨gadgets_of_chain, largeSum_of_gadgets⟩
#print axioms A000041.H2_of_LargeSum
#print axioms A000041.ladder
