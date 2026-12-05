import MUB6Joint.PilotBox.Cap2346WeightedQuartic.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.Cap2346WeightedQuartic
open scoped BigOperators

/-- The exact mass of output row 3 and product column block 8. -/
theorem mass3_8 : blockMass 3 8 = masses 3 8 := by
  decide +kernel

/-- The exact mass of output row 3 and product column block 9. -/
theorem mass3_9 : blockMass 3 9 = masses 3 9 := by
  decide +kernel

/-- The exact mass of output row 3 and product column block 10. -/
theorem mass3_10 : blockMass 3 10 = masses 3 10 := by
  decide +kernel

/-- The exact mass of output row 3 and product column block 11. -/
theorem mass3_11 : blockMass 3 11 = masses 3 11 := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346WeightedQuartic
