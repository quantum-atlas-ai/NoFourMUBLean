import MUB6Joint.FourierPilot.Seed2346Checks
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 80000
set_option maxHeartbeats 0
namespace MUB6Joint.FourierPilot.Seed2346Moment3
open QatlibOpenQuestions.MUB6.SeedAtlas.StrictEndpoints MUB6Joint.FourierTableChecks Seed2346 Seed2346Checks
theorem bound : (∑ p, (rawMoment amplitude scaled 3 p)^2) ≤
    (((3:ℕ).factorial:ℚ)*qWidth (atSeed 2346) 2)^2 := by decide +kernel
#print axioms bound
run_cmd do
  for ax in ← Lean.collectAxioms ``bound do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.FourierPilot.Seed2346Moment3
