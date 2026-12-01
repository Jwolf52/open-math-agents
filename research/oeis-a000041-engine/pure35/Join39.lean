import RatioMod
import FinMod
import E39Mod
/-! RatioMod and FinMod are the merged proofs of R1.H2.R1.H2 and R1.H2.R2.H1 (solutions renamed). -/
theorem A000041.H2_of_Far (h : A000041.E39.Far) : OMA.R_oeis_a000041_R1.H2 :=
  A000041.E39.H2_of_far OMA.finSolution OMA.ratioSolution h
#print axioms A000041.H2_of_Far
