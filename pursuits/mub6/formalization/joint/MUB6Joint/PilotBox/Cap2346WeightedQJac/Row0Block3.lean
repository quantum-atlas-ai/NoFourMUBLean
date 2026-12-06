import MUB6Joint.PilotBox.Cap2346WeightedQJac.Row0Block3.Mass0_12
import MUB6Joint.PilotBox.Cap2346WeightedQJac.Row0Block3.Mass0_13
import MUB6Joint.PilotBox.Cap2346WeightedQJac.Row0Block3.Mass0_14
import MUB6Joint.PilotBox.Cap2346WeightedQJac.Row0Block3.Mass0_15
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.PilotBox.Cap2346WeightedQJac
run_cmd do
  for decl in [``mass0_12, ``mass0_13, ``mass0_14, ``mass0_15] do
    let axs ← Lean.collectAxioms decl
    Lean.logInfo m!"{decl}: {axs}"
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.PilotBox.Cap2346WeightedQJac
