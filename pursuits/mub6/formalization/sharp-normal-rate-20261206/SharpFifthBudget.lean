import MUB6Joint.Seed3SharpScalarBudget
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed3SharpScalar
def fifthTerm (i : Fin 90) : ℚ :=
  ampTable i*((speed i)^5+10*curvTable i*(speed i)^3+15*(curvTable i)^2*speed i)
theorem fifth_budget : (∑ i, fifthTerm i)≤L5 := by decide +kernel
#print axioms fifth_budget
run_cmd do
  for ax in ← Lean.collectAxioms ``fifth_budget do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.Seed3SharpScalar
