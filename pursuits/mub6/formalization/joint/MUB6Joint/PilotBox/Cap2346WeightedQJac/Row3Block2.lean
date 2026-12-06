import MUB6Joint.PilotBox.Cap2346WeightedQJac.Row3Block2.Mass3_8
import MUB6Joint.PilotBox.Cap2346WeightedQJac.Row3Block2.Mass3_9
import MUB6Joint.PilotBox.Cap2346WeightedQJac.Row3Block2.Mass3_10
import MUB6Joint.PilotBox.Cap2346WeightedQJac.Row3Block2.Mass3_11
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.PilotBox.Cap2346WeightedQJac
run_cmd do
  for decl in [``mass3_8, ``mass3_9, ``mass3_10, ``mass3_11] do
    let axs ← Lean.collectAxioms decl
    Lean.logInfo m!"{decl}: {axs}"
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.PilotBox.Cap2346WeightedQJac
