import RatioMod
import E36Mod
/-! RatioMod is the merged proof of R1.H2.R1.H2 (PR 45041), `OMA.solution` renamed to `OMA.ratioSolution`. -/
theorem A000041.H2_of_Divisibility (dv : A000041.E36.Divisibility) : OMA.R_oeis_a000041_R1.H2 :=
  A000041.E36.H2_of_divisibility OMA.ratioSolution dv
#print axioms A000041.H2_of_Divisibility
