import QatlibOpenQuestions.OpenQuestions.MUB6.PublishedFlat.SourceGerm
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPublishedProjection
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.PhysicalWeights
open Matrix
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open StoredJacobian (P rows)
open GramContinuation (Phase phaseMatrix6)
open NormalBasis (horizontal)
open PublishedFlat.Physical (whole)
open ForcedCompletion.Seed0 (joinBlocks splitIndices)
open SideGram (E B C phaseMatrix sidePhases seedPhases cis side_as_phases)
open ProjectedGram (centerWeights)

/-- Completion of the two source side blocks has its original dephased first column. -/
theorem first_column (t : Fin 4 → ℝ) (h v : Space) (i : Fin 6) : whole t h v i 0 = 1 := by
  unfold whole joinBlocks
  change (Matrix.fromBlocks (E t) (B h) (C v) (ForcedCompletion.forced (B h) (C v) (E t)))
    (splitIndices i) (splitIndices (0 : Fin 6)) = _
  have hz : splitIndices (0 : Fin 6) = Sum.inl 0 := rfl
  rw [hz]
  cases e : splitIndices i with
  | inl a =>
    change E t a 0 = _
    fin_cases a <;> simp [E, phaseMatrix, seedPhases, cis]
  | inr a =>
    change C v a 0 = _
    rw [C, side_as_phases]
    fin_cases a <;> simp [phaseMatrix, sidePhases, cis]

/-- The direct Gram equation at the horizontal phase lift uses exactly the physical product weights. -/
theorem same_weights (t : Fin 4 → ℝ) (h v : Space) (q : Phase)
    (base : whole t h v = phaseMatrix6 q) (p : P) (k : Fin 6) :
    centerWeights (horizontal q) p k =
      whole t h v (rows p).1 k * star (whole t h v (rows p).2 k) :=
  PublishedProjection.frozen_weights q _ base (first_column t h v) p k

#print axioms same_weights
run_cmd do
  for ax in ← Lean.collectAxioms ``same_weights do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.PhysicalWeights
