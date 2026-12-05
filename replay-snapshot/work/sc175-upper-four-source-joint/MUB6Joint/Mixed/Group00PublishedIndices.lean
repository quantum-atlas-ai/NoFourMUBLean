import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group00
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.MixedFourier.SourceTube
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- Read each of the four original indices from its verified enclosure record. -/
def published_id (i : Fin 4) : Fin 2775 := (Group00.records.get i).1

/-- These are the literal original positions whose rows the atlas replaces. -/
theorem published_ids (i : Fin 4) :
    published_id i = (![2346, 2569, 2598, 2634] : Fin 4 → Fin 2775) i := by
  fin_cases i <;> rfl

/-- Every original index selects a unique certified Fourier enclosure. -/
theorem published_inj : Function.Injective published_id := by
  intro i j same
  have distinct : ∀ a b : Fin 4,
      (![2346, 2569, 2598, 2634] : Fin 4 → Fin 2775) a =
        (![2346, 2569, 2598, 2634] : Fin 4 → Fin 2775) b → a = b := by
    decide +kernel
  exact distinct i j (by simpa only [published_ids] using same)

#print axioms published_inj
run_cmd do
  for decl in [``published_ids, ``published_inj] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.SourceTube
