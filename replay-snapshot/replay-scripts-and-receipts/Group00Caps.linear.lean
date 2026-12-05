import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2346.Result
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2569.Result
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2598.Result
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2634.Result
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group00
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.MixedFourier.PilotCaps
open QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar
open QatlibOpenQuestions.MUB6.FourierSeedReuse

private structure Family where
  n : Nat
  caps : Fin n → Cap
  hasHit : ∀ {r : ℝ}, 0 < r → ∀ {w : Fin 4 → ℝ}, Real.sqrt (∑ k, w k ^ 2) = r →
    ∃ j, (caps j).Hits r w

private def families : Fin 4 → Family :=
  ![⟨58, Generated.Seed2346.caps, Generated.Seed2346.sphereCovered⟩,
    ⟨55, Generated.Seed2569.caps, Generated.Seed2569.sphereCovered⟩,
    ⟨22, Generated.Seed2598.caps, Generated.Seed2598.sphereCovered⟩,
    ⟨45, Generated.Seed2634.caps, Generated.Seed2634.sphereCovered⟩]

/-- The cap families follow the order of the four checked source enclosures. -/
def published (i : Fin 4) : (Σ m : Nat, Fin m → Cap) :=
  ⟨(families i).n, (families i).caps⟩

private theorem common_radius (i : Fin 4) :
    (Group00.records.get i).2.val.radius = (5764607523034235 : ℚ) / 288230376151711744 := by
  fin_cases i <;> rfl

/-- At the released radius every boundary direction lies in one of this seed's own published caps. -/
theorem covers (i : Fin 4) {w : Fin 4 → ℝ}
    (hw : Real.sqrt (∑ k, w k ^ 2) = ((Group00.records.get i).2.val.radius : ℝ)) :
    ∃ j, ((published i).2 j).Hits ((Group00.records.get i).2.val.radius : ℝ) w := by
  apply (families i).hasHit _ hw
  apply (Rat.cast_pos (K := ℝ)).mpr
  rw [common_radius]
  norm_num

#print axioms covers
run_cmd do
  for ax in ← Lean.collectAxioms ``covers do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end MUB6Joint.MixedFourier.PilotCaps
