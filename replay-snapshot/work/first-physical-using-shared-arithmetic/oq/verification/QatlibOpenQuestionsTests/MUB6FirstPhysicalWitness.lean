module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstPhysicalWitness
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

open Matrix
open QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.SeedAtlas.Affine
open QatlibOpenQuestions.MUB6.SeedAtlas.Affine.Seed0
open Neighborhood.Seed0 ObservedSides FirstActualEnclosure GramContinuation

/-- All four source coordinates are free on the released ellipsoid. Require both side signs,
every entry and row of the dephased matrix, the actual corner, the two unit rephasings,
and the strict error for the same phase witness. -/
example (w : Fin 4 → ℝ) (hw : Real.sqrt (∑ j, w j^2) ≤ (originalRadius : ℝ)) :
    19 < strictR (sourcePhase w) ∧ ∃ q : Phase,
      (∀ i j, Complex.normSq (phaseMatrix6 (gauge q) i j) = 1) ∧
      gram (gauge q) = (6 : ℂ) • (1 : CM) ∧
      (∀ i, phaseMatrix6 (gauge q) 0 i = 1 ∧ phaseMatrix6 (gauge q) i 0 = 1) ∧
      (phaseMatrix6 (gauge q)).submatrix front front = SideGram.E (physicalSeed w) ∧
      0 < (SignatureContinuation.sourcePsi (upperRight q)).im ∧
      (SignatureContinuation.sourcePsi (lowerLeft q)).im < 0 ∧
      (∃ r c : Fin 6 → ℂ, (∀ i, Complex.normSq (r i) = 1) ∧
        (∀ j, Complex.normSq (c j) = 1) ∧
        ∀ i j, phaseMatrix6 q i j = r i * phaseMatrix6 (gauge q) i j * c j) ∧
      Real.sqrt (∑ i, ∑ j, (q i j - NormalGram.lift StoredJacobian.Seed0.stored i j -
        MatchedPhaseError.tangent storedDirections (sourcePoint w) i j)^2) <
        (WholeBall.Seed0.calibrated.budget : ℝ) := by
  obtain ⟨strict, q, ⟨unit, orth, axes, corner, signs, phases⟩, err⟩ :=
    FirstCubic.first_seed_witness w hw
  exact ⟨strict, q, unit, orth, axes, corner, signs.1, signs.2, phases, err⟩

#print axioms FirstCubic.first_seed_witness
run_cmd do
  for n in [``FirstCubic.released_signed_chart, ``FirstCubic.first_seed_witness] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "unexpected axiom in {n}: {a}"
