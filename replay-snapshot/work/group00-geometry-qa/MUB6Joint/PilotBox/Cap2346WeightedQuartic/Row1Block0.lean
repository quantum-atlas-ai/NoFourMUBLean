import MUB6Joint.PilotBox.Cap2346WeightedQuartic.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.Cap2346WeightedQuartic
open scoped BigOperators

/-- The exact mass of output row 1 and product column block 0. -/
theorem mass1_0 : blockMass 1 0 = masses 1 0 := by
  decide +kernel

/-- The exact mass of output row 1 and product column block 1. -/
theorem mass1_1 : blockMass 1 1 = masses 1 1 := by
  decide +kernel

/-- The exact mass of output row 1 and product column block 2. -/
theorem mass1_2 : blockMass 1 2 = masses 1 2 := by
  decide +kernel

/-- The exact mass of output row 1 and product column block 3. -/
theorem mass1_3 : blockMass 1 3 = masses 1 3 := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346WeightedQuartic
