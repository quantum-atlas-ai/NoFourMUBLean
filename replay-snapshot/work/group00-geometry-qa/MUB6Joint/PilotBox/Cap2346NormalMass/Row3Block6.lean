import MUB6Joint.PilotBox.Cap2346NormalMass.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346NormalMass
open scoped BigOperators

/-- Exact mass of output row 3, product column block 18. -/
theorem mass3_18 : blockMass 3 18 = masses 3 18 := by
  decide +kernel

/-- Exact mass of output row 3, product column block 19. -/
theorem mass3_19 : blockMass 3 19 = masses 3 19 := by
  decide +kernel

/-- Exact mass of output row 3, product column block 20. -/
theorem mass3_20 : blockMass 3 20 = masses 3 20 := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346NormalMass
