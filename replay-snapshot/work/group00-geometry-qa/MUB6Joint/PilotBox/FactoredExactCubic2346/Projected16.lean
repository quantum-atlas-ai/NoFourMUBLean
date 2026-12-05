import MUB6Joint.PilotBox.FactoredExactCubic2346.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.FactoredExactCubic2346

/-- The original projected cubic coefficients in row 16 agree with the checked table. -/
theorem projected16 (j : Fin 64) : projectedMatch 16 j := by
  unfold projectedMatch
  fin_cases j <;> decide +kernel

#print axioms projected16

end MUB6Joint.PilotBox.FactoredExactCubic2346
