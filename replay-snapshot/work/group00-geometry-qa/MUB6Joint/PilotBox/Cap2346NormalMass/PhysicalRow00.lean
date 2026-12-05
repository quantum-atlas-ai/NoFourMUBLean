import MUB6Joint.PilotBox.Cap2346NormalMass.PhysicalData
import MUB6Joint.PilotBox.Cap2346NormalMass.PhysicalPilot

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346NormalMass
open scoped BigOperators

/-- All product columns of the frozen box agree in output row 0. -/
theorem entries0 (b j : Fin 21) : entryMatches 0 (MixedTensor.order 21 21 (b,j)) := by
  fin_cases b
  · exact entries_first j
  · revert j
    decide +kernel
  · revert j
    decide +kernel
  · revert j
    decide +kernel
  · revert j
    decide +kernel
  · revert j
    decide +kernel
  · revert j
    decide +kernel
  · revert j
    decide +kernel
  · revert j
    decide +kernel
  · revert j
    decide +kernel
  · revert j
    decide +kernel
  · revert j
    decide +kernel
  · revert j
    decide +kernel
  · revert j
    decide +kernel
  · revert j
    decide +kernel
  · revert j
    decide +kernel
  · revert j
    decide +kernel
  · revert j
    decide +kernel
  · revert j
    decide +kernel
  · revert j
    decide +kernel
  · revert j
    decide +kernel

end MUB6Joint.PilotBox.Cap2346NormalMass
