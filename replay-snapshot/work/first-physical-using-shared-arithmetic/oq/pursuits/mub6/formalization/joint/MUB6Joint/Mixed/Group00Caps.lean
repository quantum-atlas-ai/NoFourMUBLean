import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2346.Result
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2569.Result
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2598.Result
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2634.Result
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group00
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.MixedFourier.PilotCaps
open QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- The cap families follow the order of the four checked source enclosures. -/
def published : Fin 4 → (Σ m : Nat, Fin m → Cap) :=
  ![⟨58, Generated.Seed2346.caps⟩, ⟨55, Generated.Seed2569.caps⟩, ⟨22, Generated.Seed2598.caps⟩, ⟨45, Generated.Seed2634.caps⟩]

private theorem source_radius : ∀ i : Fin 4, 0 < (Group00.records.get i).2.val.radius := by decide +kernel

/-- At the released radius every boundary direction lies in one of this same seed’s published caps. -/
theorem covers (i : Fin 4) {w : Fin 4 → ℝ}
    (hw : Real.sqrt (∑ k, w k ^ 2) = ((Group00.records.get i).2.val.radius : ℝ)) :
    ∃ j, ((published i).2 j).Hits ((Group00.records.get i).2.val.radius : ℝ) w := by
  have positive : 0 < ((Group00.records.get i).2.val.radius : ℝ) :=
    (Rat.cast_pos (K := ℝ)).mpr (source_radius i)
  fin_cases i
  · exact Generated.Seed2346.sphereCovered positive hw
  · exact Generated.Seed2569.sphereCovered positive hw
  · exact Generated.Seed2598.sphereCovered positive hw
  · exact Generated.Seed2634.sphereCovered positive hw

#print axioms covers
run_cmd do
  for ax in ← Lean.collectAxioms ``covers do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end MUB6Joint.MixedFourier.PilotCaps
