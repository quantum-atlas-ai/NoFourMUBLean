import MUB6Joint.PilotBox.Cap2346WeightedQuartic.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.Cap2346WeightedQuartic
open scoped BigOperators

/-- The exact mass of output row 2 and product column block 0. -/
theorem mass2_0 : blockMass 2 0 = masses 2 0 := by
  decide +kernel

/-- The exact mass of output row 2 and product column block 1. -/
theorem mass2_1 : blockMass 2 1 = masses 2 1 := by
  decide +kernel

/-- The exact mass of output row 2 and product column block 2. -/
theorem mass2_2 : blockMass 2 2 = masses 2 2 := by
  decide +kernel

/-- The exact mass of output row 2 and product column block 3. -/
theorem mass2_3 : blockMass 2 3 = masses 2 3 := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346WeightedQuartic
