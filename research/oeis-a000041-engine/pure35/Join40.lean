import RatioMod
import FinMod
import E40Mod
/-! RatioMod and FinMod are the merged proofs of R1.H2.R1.H2 and R1.H2.R2.H1 (solutions renamed). -/
open A000041.E40 in
theorem A000041.H2_of_Chain (h : Chain) : OMA.R_oeis_a000041_R1.H2 := H2_of_chain OMA.finSolution h
open A000041.E40 in
theorem A000041.far_unblocked_choice_chain :
    (A000041.E39.Far → Unblocked) ∧ (Unblocked → Choice) ∧ (Choice → Chain) :=
  ⟨unblocked_of_far, choice_of_unblocked OMA.ratioSolution, chain_of_choice OMA.ratioSolution⟩
#print axioms A000041.H2_of_Chain
#print axioms A000041.far_unblocked_choice_chain
