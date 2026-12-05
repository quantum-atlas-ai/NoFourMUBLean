import MUB6Joint.PilotBox.Cap2346NormalMass.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346NormalMass
open scoped BigOperators

/-- Exact mass of output row 1, product column block 3. -/
theorem mass1_3 : blockMass 1 3 = masses 1 3 := by
  decide +kernel

/-- Exact mass of output row 1, product column block 4. -/
theorem mass1_4 : blockMass 1 4 = masses 1 4 := by
  decide +kernel

/-- Exact mass of output row 1, product column block 5. -/
theorem mass1_5 : blockMass 1 5 = masses 1 5 := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346NormalMass
