import MUB6Joint.PilotBox.Cap2346WeightedQJac.Row3Block3.Mass3_12
import MUB6Joint.PilotBox.Cap2346WeightedQJac.Row3Block3.Mass3_13
import MUB6Joint.PilotBox.Cap2346WeightedQJac.Row3Block3.Mass3_14
import MUB6Joint.PilotBox.Cap2346WeightedQJac.Row3Block3.Mass3_15
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.PilotBox.Cap2346WeightedQJac
run_cmd do
  for decl in [``mass3_12, ``mass3_13, ``mass3_14, ``mass3_15] do
    let axs ← Lean.collectAxioms decl
    Lean.logInfo m!"{decl}: {axs}"
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.PilotBox.Cap2346WeightedQJac
