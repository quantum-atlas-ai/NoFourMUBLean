import MUB6Joint.PilotBox.Cap2346WeightedQJac.Row1Block3.Mass1_12
import MUB6Joint.PilotBox.Cap2346WeightedQJac.Row1Block3.Mass1_13
import MUB6Joint.PilotBox.Cap2346WeightedQJac.Row1Block3.Mass1_14
import MUB6Joint.PilotBox.Cap2346WeightedQJac.Row1Block3.Mass1_15
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.PilotBox.Cap2346WeightedQJac
run_cmd do
  for decl in [``mass1_12, ``mass1_13, ``mass1_14, ``mass1_15] do
    let axs ← Lean.collectAxioms decl
    Lean.logInfo m!"{decl}: {axs}"
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.PilotBox.Cap2346WeightedQJac
