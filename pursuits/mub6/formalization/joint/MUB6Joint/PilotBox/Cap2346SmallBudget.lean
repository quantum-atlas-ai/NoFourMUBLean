import MUB6Joint.PilotBox.FrobeniusBudget
import MUB6Joint.PilotBox.QuadraticScalars
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.Cap2346SmallBudget
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- Recompute the derivative bound at the normal radius used by the first published cap. -/
def entry : QuadraticNumeric.Entry :=
  FrobeniusBudget.update { QuadraticNumeric.seed2346 with tau := 59/50000 }
    (3/65536) (6490425/16384) (10069105/32768) (1387377/65536) (1681855/8192)

/-- This smaller normal radius keeps the original parameter and phase budgets. -/
def limits := QuadraticScalars.ofDirect entry

/-- The original predictor is contractive on the smaller normal correction tube. -/
theorem accepted : limits.passes = true ∧ limits.r = Group00.seed2346.radius ∧
    limits.budget = Group00.seed2346.normal :=
  ⟨QuadraticScalars.passes entry (by unfold QuadraticNumeric.Entry.Valid; decide +kernel), rfl, rfl⟩

#print axioms accepted
run_cmd do
  for ax in ← Lean.collectAxioms ``accepted do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end MUB6Joint.PilotBox.Cap2346SmallBudget
