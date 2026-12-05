import MUB6Joint.PilotBox.Cap2346NormalMass.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346NormalMass
open scoped BigOperators

/-- Exact mass of output row 3, product column block 6. -/
theorem mass3_6 : blockMass 3 6 = masses 3 6 := by
  decide +kernel

/-- Exact mass of output row 3, product column block 7. -/
theorem mass3_7 : blockMass 3 7 = masses 3 7 := by
  decide +kernel

/-- Exact mass of output row 3, product column block 8. -/
theorem mass3_8 : blockMass 3 8 = masses 3 8 := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346NormalMass
