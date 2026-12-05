module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasMatchedRadicals
import Lean.Util.CollectAxioms

/-! The two complex roots and phase error of one physical representative on the released ellipsoid. -/

set_option autoImplicit false
set_option warningAsError true

open QatlibOpenQuestions.MUB6.SeedAtlas
open Neighborhood.Seed0 GramContinuation ObservedSides SignatureContinuation SourceChartCoordinates

example (w : Fin 4 → ℝ) (hw : Real.sqrt (∑ a, w a ^ 2) ≤ (originalRadius : ℝ)) :
    let p := SpecifiedSides.params (physicalSeed w)
    19 < Affine.strictR p ∧ ∃ q : Phase, FirstCubic.represents w q ∧
      2 * (-sourcePsi (upperRight q)) =
        (MatchedRadicals.chi p : ℂ) - (Real.sqrt (Affine.strictR p) : ℂ) * Complex.I ∧
      2 * (-sourcePsi (lowerLeft q)) =
        (MatchedRadicals.chi p : ℂ) + (Real.sqrt (Affine.strictR p) : ℂ) * Complex.I ∧
      Real.sqrt (∑ i, ∑ j, (q i j - NormalGram.lift StoredJacobian.Seed0.stored i j -
        MatchedPhaseError.tangent FirstActualEnclosure.storedDirections (ObservedSides.sourcePoint w) i j)^2) <
        (WholeBall.Seed0.calibrated.budget : ℝ) :=
  MatchedRadicals.first_seed_roots w hw

#print axioms MatchedRadicals.first_seed_roots
run_cmd do
  for ax in ← Lean.collectAxioms ``MatchedRadicals.first_seed_roots do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
