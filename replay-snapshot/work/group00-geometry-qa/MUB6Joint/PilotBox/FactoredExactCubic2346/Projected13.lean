import MUB6Joint.PilotBox.FactoredExactCubic2346.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.FactoredExactCubic2346

/-- The original projected cubic coefficients in row 13 agree with the checked table. -/
theorem projected13 (j : Fin 64) : projectedMatch 13 j := by
  unfold projectedMatch
  fin_cases j <;> decide +kernel

#print axioms projected13

end MUB6Joint.PilotBox.FactoredExactCubic2346
