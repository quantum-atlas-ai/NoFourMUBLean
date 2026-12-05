import MUB6Joint.PilotBox.Cap2346NormalMass.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346NormalMass
open scoped BigOperators

/-- Exact mass of output row 2, product column block 3. -/
theorem mass2_3 : blockMass 2 3 = masses 2 3 := by
  decide +kernel

/-- Exact mass of output row 2, product column block 4. -/
theorem mass2_4 : blockMass 2 4 = masses 2 4 := by
  decide +kernel

/-- Exact mass of output row 2, product column block 5. -/
theorem mass2_5 : blockMass 2 5 = masses 2 5 := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346NormalMass
