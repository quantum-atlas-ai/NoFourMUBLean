import MUB6Joint.PilotBox.Cap2346NormalMass.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346NormalMass
open scoped BigOperators

/-- Exact mass of output row 2, product column block 6. -/
theorem mass2_6 : blockMass 2 6 = masses 2 6 := by
  decide +kernel

/-- Exact mass of output row 2, product column block 7. -/
theorem mass2_7 : blockMass 2 7 = masses 2 7 := by
  decide +kernel

/-- Exact mass of output row 2, product column block 8. -/
theorem mass2_8 : blockMass 2 8 = masses 2 8 := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346NormalMass
