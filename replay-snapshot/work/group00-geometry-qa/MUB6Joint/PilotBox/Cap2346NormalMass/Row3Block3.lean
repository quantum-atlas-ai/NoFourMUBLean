import MUB6Joint.PilotBox.Cap2346NormalMass.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346NormalMass
open scoped BigOperators

/-- Exact mass of output row 3, product column block 9. -/
theorem mass3_9 : blockMass 3 9 = masses 3 9 := by
  decide +kernel

/-- Exact mass of output row 3, product column block 10. -/
theorem mass3_10 : blockMass 3 10 = masses 3 10 := by
  decide +kernel

/-- Exact mass of output row 3, product column block 11. -/
theorem mass3_11 : blockMass 3 11 = masses 3 11 := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346NormalMass
