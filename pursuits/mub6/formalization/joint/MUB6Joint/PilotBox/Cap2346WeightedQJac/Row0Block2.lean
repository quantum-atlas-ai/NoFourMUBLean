import MUB6Joint.PilotBox.Cap2346WeightedQJac.Row0Block2.Mass0_8
import MUB6Joint.PilotBox.Cap2346WeightedQJac.Row0Block2.Mass0_9
import MUB6Joint.PilotBox.Cap2346WeightedQJac.Row0Block2.Mass0_10
import MUB6Joint.PilotBox.Cap2346WeightedQJac.Row0Block2.Mass0_11
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.PilotBox.Cap2346WeightedQJac
run_cmd do
  for decl in [``mass0_8, ``mass0_9, ``mass0_10, ``mass0_11] do
    let axs ← Lean.collectAxioms decl
    Lean.logInfo m!"{decl}: {axs}"
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.PilotBox.Cap2346WeightedQJac
