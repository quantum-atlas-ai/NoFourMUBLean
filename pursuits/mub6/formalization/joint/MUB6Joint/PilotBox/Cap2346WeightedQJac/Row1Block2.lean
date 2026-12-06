import MUB6Joint.PilotBox.Cap2346WeightedQJac.Row1Block2.Mass1_8
import MUB6Joint.PilotBox.Cap2346WeightedQJac.Row1Block2.Mass1_9
import MUB6Joint.PilotBox.Cap2346WeightedQJac.Row1Block2.Mass1_10
import MUB6Joint.PilotBox.Cap2346WeightedQJac.Row1Block2.Mass1_11
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.PilotBox.Cap2346WeightedQJac
run_cmd do
  for decl in [``mass1_8, ``mass1_9, ``mass1_10, ``mass1_11] do
    let axs ← Lean.collectAxioms decl
    Lean.logInfo m!"{decl}: {axs}"
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.PilotBox.Cap2346WeightedQJac
