import MUB6Joint.PilotBox.Cap2346NormalMass.PhysicalData

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346NormalMass
open scoped BigOperators

/-- All product columns of the frozen box agree in output row 19. -/
theorem entries19 (b j : Fin 21) : entryMatches 19 (MixedTensor.order 21 21 (b,j)) := by
  fin_cases b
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
  · revert j
    decide +kernel

end MUB6Joint.PilotBox.Cap2346NormalMass
