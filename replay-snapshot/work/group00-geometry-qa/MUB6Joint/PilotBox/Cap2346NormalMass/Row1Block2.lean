import MUB6Joint.PilotBox.Cap2346NormalMass.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346NormalMass
open scoped BigOperators

/-- Exact mass of output row 1, product column block 6. -/
theorem mass1_6 : blockMass 1 6 = masses 1 6 := by
  decide +kernel

/-- Exact mass of output row 1, product column block 7. -/
theorem mass1_7 : blockMass 1 7 = masses 1 7 := by
  decide +kernel

/-- Exact mass of output row 1, product column block 8. -/
theorem mass1_8 : blockMass 1 8 = masses 1 8 := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346NormalMass
