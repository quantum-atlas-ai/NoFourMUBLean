import MUB6Joint.PilotBox.Cap2346NormalMass.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346NormalMass
open scoped BigOperators

/-- Exact mass of output row 1, product column block 18. -/
theorem mass1_18 : blockMass 1 18 = masses 1 18 := by
  decide +kernel

/-- Exact mass of output row 1, product column block 19. -/
theorem mass1_19 : blockMass 1 19 = masses 1 19 := by
  decide +kernel

/-- Exact mass of output row 1, product column block 20. -/
theorem mass1_20 : blockMass 1 20 = masses 1 20 := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346NormalMass
