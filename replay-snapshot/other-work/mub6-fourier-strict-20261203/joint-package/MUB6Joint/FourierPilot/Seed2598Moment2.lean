import MUB6Joint.FourierPilot.Seed2598Checks
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 80000
set_option maxHeartbeats 0
namespace MUB6Joint.FourierPilot.Seed2598Moment2
open QatlibOpenQuestions.MUB6.SeedAtlas.StrictEndpoints MUB6Joint.FourierTableChecks Seed2598 Seed2598Checks
theorem bound : (∑ p, (rawMoment amplitude scaled 2 p)^2) ≤
    (((2:ℕ).factorial:ℚ)*qWidth (atSeed 2598) 1)^2 := by decide +kernel
#print axioms bound
run_cmd do
  for ax in ← Lean.collectAxioms ``bound do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.FourierPilot.Seed2598Moment2
