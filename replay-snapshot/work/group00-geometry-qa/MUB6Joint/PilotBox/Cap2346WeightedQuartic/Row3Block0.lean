import MUB6Joint.PilotBox.Cap2346WeightedQuartic.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.Cap2346WeightedQuartic
open scoped BigOperators

/-- The exact mass of output row 3 and product column block 0. -/
theorem mass3_0 : blockMass 3 0 = masses 3 0 := by
  decide +kernel

/-- The exact mass of output row 3 and product column block 1. -/
theorem mass3_1 : blockMass 3 1 = masses 3 1 := by
  decide +kernel

/-- The exact mass of output row 3 and product column block 2. -/
theorem mass3_2 : blockMass 3 2 = masses 3 2 := by
  decide +kernel

/-- The exact mass of output row 3 and product column block 3. -/
theorem mass3_3 : blockMass 3 3 = masses 3 3 := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346WeightedQuartic
