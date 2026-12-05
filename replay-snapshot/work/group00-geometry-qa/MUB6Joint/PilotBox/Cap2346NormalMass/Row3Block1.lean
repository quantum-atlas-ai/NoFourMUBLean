import MUB6Joint.PilotBox.Cap2346NormalMass.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346NormalMass
open scoped BigOperators

/-- Exact mass of output row 3, product column block 3. -/
theorem mass3_3 : blockMass 3 3 = masses 3 3 := by
  decide +kernel

/-- Exact mass of output row 3, product column block 4. -/
theorem mass3_4 : blockMass 3 4 = masses 3 4 := by
  decide +kernel

/-- Exact mass of output row 3, product column block 5. -/
theorem mass3_5 : blockMass 3 5 = masses 3 5 := by
  decide +kernel

end MUB6Joint.PilotBox.Cap2346NormalMass
