import RatioMod
import E37Mod
/-! RatioMod is the merged proof of R1.H2.R1.H2 (PR 45041), `OMA.solution` renamed to `OMA.ratioSolution`. -/
theorem A000041.H2_of_Tail (h : A000041.E37.Tail) : OMA.R_oeis_a000041_R1.H2 :=
  A000041.E37.H2_of_tail OMA.ratioSolution h
#print axioms A000041.H2_of_Tail
