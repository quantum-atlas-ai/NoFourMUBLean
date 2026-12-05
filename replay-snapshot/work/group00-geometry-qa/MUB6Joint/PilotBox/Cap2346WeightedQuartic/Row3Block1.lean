import MUB6Joint.PilotBox.Cap2346WeightedQuartic.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.Cap2346WeightedQuartic
open scoped BigOperators

/-- The exact mass of output row 3 and product column block 4. -/
theorem mass3_4 : blockMass 3 4 = masses 3 4 := by
  decide +kernel

/-- The exact mass of output row 3 and product column block 5. -/
theorem mass3_5 : blockMass 3 5 = masses 3 5 := by
  decide +kernel

/-- The exact mass of output row 3 and product column block 6. -/
theorem mass3_6 : blockMass 3 6 = masses 3 6 := by
  decide +kernel

/-- The exact mass of output row 3 and product column block 7. -/
theorem mass3_7 : blockMass 3 7 = masses 3 7 := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346WeightedQuartic
