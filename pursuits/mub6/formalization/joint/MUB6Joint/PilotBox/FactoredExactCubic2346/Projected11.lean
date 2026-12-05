import MUB6Joint.PilotBox.FactoredExactCubic2346.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.FactoredExactCubic2346

/-- The original projected cubic coefficients in row 11 agree with the checked table. -/
theorem projected11 (j : Fin 64) : projectedMatch 11 j := by
  unfold projectedMatch
  fin_cases j <;> decide +kernel

#print axioms projected11

end MUB6Joint.PilotBox.FactoredExactCubic2346
