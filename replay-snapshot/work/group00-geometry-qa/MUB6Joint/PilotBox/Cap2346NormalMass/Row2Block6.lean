import MUB6Joint.PilotBox.Cap2346NormalMass.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346NormalMass
open scoped BigOperators

/-- Exact mass of output row 2, product column block 18. -/
theorem mass2_18 : blockMass 2 18 = masses 2 18 := by
  decide +kernel

/-- Exact mass of output row 2, product column block 19. -/
theorem mass2_19 : blockMass 2 19 = masses 2 19 := by
  decide +kernel

/-- Exact mass of output row 2, product column block 20. -/
theorem mass2_20 : blockMass 2 20 = masses 2 20 := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346NormalMass
