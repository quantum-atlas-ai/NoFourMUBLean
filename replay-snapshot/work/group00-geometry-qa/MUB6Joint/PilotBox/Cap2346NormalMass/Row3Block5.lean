import MUB6Joint.PilotBox.Cap2346NormalMass.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346NormalMass
open scoped BigOperators

/-- Exact mass of output row 3, product column block 15. -/
theorem mass3_15 : blockMass 3 15 = masses 3 15 := by
  decide +kernel

/-- Exact mass of output row 3, product column block 16. -/
theorem mass3_16 : blockMass 3 16 = masses 3 16 := by
  decide +kernel

/-- Exact mass of output row 3, product column block 17. -/
theorem mass3_17 : blockMass 3 17 = masses 3 17 := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346NormalMass
