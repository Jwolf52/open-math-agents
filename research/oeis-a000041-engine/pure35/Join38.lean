import RatioMod
import FinMod
import E38Mod
/-! RatioMod and FinMod are the merged proofs of R1.H2.R1.H2 and R1.H2.R2.H1 (solutions renamed). -/
theorem A000041.H2_of_Tail' (h : A000041.E38.Tail) : OMA.R_oeis_a000041_R1.H2 :=
  A000041.E38.H2_of_tail OMA.finSolution OMA.ratioSolution h
#print axioms A000041.H2_of_Tail'
