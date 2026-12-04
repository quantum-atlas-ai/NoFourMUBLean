module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group00
import Lean.Util.CollectAxioms
import Mathlib.Tactic.FinCases

/-! The published source indices of the four pilot Fourier seeds.
oq_supports: mub6
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace QatlibOpenQuestions.MUB6.FourierSeedReuse.Group00

/-- Project the four source indices before running any finite checks on them. -/
theorem indices_eq (i : Fin 4) :
    (records.get i).1 = (![2346, 2569, 2598, 2634] : Fin 4 → Fin 2775) i := by
  fin_cases i <;> rfl

/-- None of the released pilot seeds occupies the first position in the atlas. -/
theorem first_not_released (i : Fin 4) : (records.get i).1 ≠ 0 := by
  rw [indices_eq]
  have checked : ∀ j : Fin 4, (![2346, 2569, 2598, 2634] : Fin 4 → Fin 2775) j ≠ 0 := by
    decide +kernel
  exact checked i

#print axioms first_not_released
run_cmd do
  for decl in #[``indices_eq, ``first_not_released] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"

end QatlibOpenQuestions.MUB6.FourierSeedReuse.Group00
