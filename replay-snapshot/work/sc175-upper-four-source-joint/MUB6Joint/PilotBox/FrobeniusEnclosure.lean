import MUB6Joint.PilotBox.FrobeniusBudget
import MUB6Joint.PilotBox.QuadraticScalars

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.FrobeniusEnclosure
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- Seed 2346 meets the scalar conditions at the exact released radius and phase budget. -/
theorem at2346 :
    (QuadraticScalars.ofDirect FrobeniusBudget.seed2346).passes = true ∧
    (QuadraticScalars.ofDirect FrobeniusBudget.seed2346).r = Group00.seed2346.radius ∧
    (QuadraticScalars.ofDirect FrobeniusBudget.seed2346).budget = Group00.seed2346.normal :=
  ⟨QuadraticScalars.passes _ FrobeniusBudget.checked2346, rfl, rfl⟩

#print axioms at2346

/-- Seed 2569 meets the scalar conditions at the exact released radius and phase budget. -/
theorem at2569 :
    (QuadraticScalars.ofDirect FrobeniusBudget.seed2569).passes = true ∧
    (QuadraticScalars.ofDirect FrobeniusBudget.seed2569).r = Group00.seed2569.radius ∧
    (QuadraticScalars.ofDirect FrobeniusBudget.seed2569).budget = Group00.seed2569.normal :=
  ⟨QuadraticScalars.passes _ FrobeniusBudget.checked2569, rfl, rfl⟩

#print axioms at2569

/-- Seed 2598 meets the scalar conditions at the exact released radius and phase budget. -/
theorem at2598 :
    (QuadraticScalars.ofDirect FrobeniusBudget.seed2598).passes = true ∧
    (QuadraticScalars.ofDirect FrobeniusBudget.seed2598).r = Group00.seed2598.radius ∧
    (QuadraticScalars.ofDirect FrobeniusBudget.seed2598).budget = Group00.seed2598.normal :=
  ⟨QuadraticScalars.passes _ FrobeniusBudget.checked2598, rfl, rfl⟩

#print axioms at2598

/-- Seed 2634 meets the scalar conditions at the exact released radius and phase budget. -/
theorem at2634 :
    (QuadraticScalars.ofDirect FrobeniusBudget.seed2634).passes = true ∧
    (QuadraticScalars.ofDirect FrobeniusBudget.seed2634).r = Group00.seed2634.radius ∧
    (QuadraticScalars.ofDirect FrobeniusBudget.seed2634).budget = Group00.seed2634.normal :=
  ⟨QuadraticScalars.passes _ FrobeniusBudget.checked2634, rfl, rfl⟩

#print axioms at2634

run_cmd do
  for decl in [``at2346, ``at2569, ``at2598, ``at2634] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.FrobeniusEnclosure
