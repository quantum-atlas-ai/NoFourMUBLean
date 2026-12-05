import MUB6Joint.PilotBox.Cap2346NormalMass.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346NormalMass
open scoped BigOperators

/-- Exact mass of output row 0, product column block 18. -/
theorem mass0_18 : blockMass 0 18 = masses 0 18 := by
  decide +kernel

/-- Exact mass of output row 0, product column block 19. -/
theorem mass0_19 : blockMass 0 19 = masses 0 19 := by
  decide +kernel

/-- Exact mass of output row 0, product column block 20. -/
theorem mass0_20 : blockMass 0 20 = masses 0 20 := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346NormalMass
