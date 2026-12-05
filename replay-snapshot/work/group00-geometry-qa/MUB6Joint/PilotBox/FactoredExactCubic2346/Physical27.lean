import MUB6Joint.PilotBox.FactoredExactCubic2346.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.FactoredExactCubic2346

/-- The original physical cubic coefficients in row 27 agree with the checked table. -/
theorem physical27 (j : Fin 64) : channelMatch 27 j := by
  unfold channelMatch
  rw [packed_terms]
  fin_cases j <;> decide +kernel

#print axioms physical27

end MUB6Joint.PilotBox.FactoredExactCubic2346
