import MUB6Joint.PilotBox.Cap2346WeightedQuartic.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.Cap2346WeightedQuartic
open scoped BigOperators

/-- The exact mass of output row 0 and product column block 0. -/
theorem mass0_0 : blockMass 0 0 = masses 0 0 := by
  decide +kernel

/-- The exact mass of output row 0 and product column block 1. -/
theorem mass0_1 : blockMass 0 1 = masses 0 1 := by
  decide +kernel

/-- The exact mass of output row 0 and product column block 2. -/
theorem mass0_2 : blockMass 0 2 = masses 0 2 := by
  decide +kernel

/-- The exact mass of output row 0 and product column block 3. -/
theorem mass0_3 : blockMass 0 3 = masses 0 3 := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346WeightedQuartic
