import RatioMod
import FinMod
import E35Mod
/-! RatioMod and FinMod are the merged proofs of R1.H2.R1.H2 and R1.H2.R2.H1, with
`OMA.solution` renamed to `OMA.ratioSolution` and `OMA.finSolution`. -/
theorem A000041.H2_of_Core35_Divisibility (core : A000041.E35.Core35)
    (dv : A000041.E35.Divisibility) : OMA.R_oeis_a000041_R1.H2 :=
  A000041.E35.H2_of_divisibility OMA.finSolution OMA.ratioSolution core dv
#print axioms A000041.H2_of_Core35_Divisibility
