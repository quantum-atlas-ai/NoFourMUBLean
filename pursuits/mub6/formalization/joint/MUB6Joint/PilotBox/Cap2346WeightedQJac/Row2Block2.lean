import MUB6Joint.PilotBox.Cap2346WeightedQJac.Row2Block2.Mass2_8
import MUB6Joint.PilotBox.Cap2346WeightedQJac.Row2Block2.Mass2_9
import MUB6Joint.PilotBox.Cap2346WeightedQJac.Row2Block2.Mass2_10
import MUB6Joint.PilotBox.Cap2346WeightedQJac.Row2Block2.Mass2_11
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.PilotBox.Cap2346WeightedQJac
run_cmd do
  for decl in [``mass2_8, ``mass2_9, ``mass2_10, ``mass2_11] do
    let axs ← Lean.collectAxioms decl
    Lean.logInfo m!"{decl}: {axs}"
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.PilotBox.Cap2346WeightedQJac
