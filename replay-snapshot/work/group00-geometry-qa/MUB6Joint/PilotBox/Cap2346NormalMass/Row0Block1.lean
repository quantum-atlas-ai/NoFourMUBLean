import MUB6Joint.PilotBox.Cap2346NormalMass.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346NormalMass
open scoped BigOperators

/-- Exact mass of output row 0, product column block 3. -/
theorem mass0_3 : blockMass 0 3 = masses 0 3 := by
  decide +kernel

/-- Exact mass of output row 0, product column block 4. -/
theorem mass0_4 : blockMass 0 4 = masses 0 4 := by
  decide +kernel

/-- Exact mass of output row 0, product column block 5. -/
theorem mass0_5 : blockMass 0 5 = masses 0 5 := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346NormalMass
