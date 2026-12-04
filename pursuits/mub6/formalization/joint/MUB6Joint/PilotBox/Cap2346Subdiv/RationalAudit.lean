import MUB6Joint.PilotBox.Cap2346Subdiv.Linear
import MUB6Joint.PilotBox.Cap2346Subdiv.Hessian
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.Cap2346Subdiv

#print axioms origin_fits
#print axioms target_inverse
#print axioms linear_fits
#print axioms second_fits

run_cmd do
  for decl in #[``origin_fits, ``target_inverse, ``linear_fits, ``second_fits] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346Subdiv
