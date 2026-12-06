import MUB6Joint.PilotBox.Cap2346WeightedQJac.Row2Block3.Mass2_12
import MUB6Joint.PilotBox.Cap2346WeightedQJac.Row2Block3.Mass2_13
import MUB6Joint.PilotBox.Cap2346WeightedQJac.Row2Block3.Mass2_14
import MUB6Joint.PilotBox.Cap2346WeightedQJac.Row2Block3.Mass2_15
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.PilotBox.Cap2346WeightedQJac
run_cmd do
  for decl in [``mass2_12, ``mass2_13, ``mass2_14, ``mass2_15] do
    let axs ← Lean.collectAxioms decl
    Lean.logInfo m!"{decl}: {axs}"
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.PilotBox.Cap2346WeightedQJac
