import CoreMod
import EngineMod
/-! CoreMod is the proof of R1.H2.R4.H1 by Koutawars; EngineMod is Engine.lean. -/
theorem A000041.H2_of_Missing (h : A000041.Engine.Missing) : OMA.R_oeis_a000041_R1.H2 :=
  A000041.Engine.H2_of_missing OMA.solution h
#print axioms A000041.H2_of_Missing
