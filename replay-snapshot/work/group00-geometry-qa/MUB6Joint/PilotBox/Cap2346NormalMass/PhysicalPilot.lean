import MUB6Joint.PilotBox.Cap2346NormalMass.PhysicalData
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346NormalMass
open scoped BigOperators

/-- The first 21 entries use the actual normal basis and central product boxes. -/
theorem entries_first (j : Fin 21) : entryMatches 0 (MixedTensor.order 21 21 (0,j)) := by
  revert j
  decide +kernel

#print axioms entries_first
run_cmd do
  for ax in ← Lean.collectAxioms ``entries_first do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346NormalMass
