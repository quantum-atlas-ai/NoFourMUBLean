module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierPilotPhysicalCenters
public import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record0001
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

/-!
# The physical center of the second published seed
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace QatlibOpenQuestions.MUB6.SeedAtlas.SeedOnePhysicalCenter
open Matrix Metric QatlibOpenQuestions.MUB6.SeedSide
open FourierPilot Center Orientation SideGram Neighborhood Trig.Record0001

/-- The exact horizontal and vertical roots at original index 1 complete a
flat six-by-six matrix with the original corner and orthogonal rows and columns. -/
theorem physical : AtCenter horizontal vertical horizontalTheta horizontalCenter verticalCenter := by
  obtain ⟨h, hm, he, hd, hs⟩ := horizontal_oriented_root.exists
  obtain ⟨v, vm, ve, vd, vs⟩ := vertical_oriented_root.exists
  have order : transposeSeed (rationalPoint horizontalTheta) = rationalPoint verticalTheta := by
    funext i
    fin_cases i <;> rfl
  rw [← order] at ve
  exact ⟨h, v, hm, vm, he, ve, hs, vs, complete_roots he ve hd vd hs vs⟩

#print axioms physical
run_cmd do
  for ax in ← Lean.collectAxioms ``physical do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.SeedOnePhysicalCenter
