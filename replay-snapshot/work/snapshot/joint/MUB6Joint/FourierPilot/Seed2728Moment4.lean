import MUB6Joint.FourierPilot.Seed2728Checks
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 80000
set_option maxHeartbeats 0
namespace MUB6Joint.FourierPilot.Seed2728Moment4
open QatlibOpenQuestions.MUB6.SeedAtlas.StrictEndpoints MUB6Joint.FourierTableChecks Seed2728 Seed2728Checks
theorem bound : (∑ p, (rawMoment amplitude scaled 4 p)^2) ≤
    (((4:ℕ).factorial:ℚ)*qWidth (atSeed 2728) 3)^2 := by decide +kernel
#print axioms bound
run_cmd do
  for ax in ← Lean.collectAxioms ``bound do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.FourierPilot.Seed2728Moment4
