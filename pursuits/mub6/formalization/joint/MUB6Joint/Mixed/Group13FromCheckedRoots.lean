import MUB6Joint.Mixed.FourPlacedTransfer
import MUB6Joint.Mixed.Group00FromCheckedRoots
import MUB6Joint.Mixed.ChartRows.Group13
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Group13
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.MixedFourier.SourceTube.Group13Placed
open Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.StageC NoFourMUBs.KernelAtlas
open NoFourMUBs.KernelAtlas.X.SC175
open QatlibOpenQuestions.MUB6
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- The checked tangent fit at each original index of Group13. -/
private def fit : Fin 4 → FourierTube.Fit :=
  ![FourierTube.Group13.fit2730, FourierTube.Group13.fit2731,
    FourierTube.Group13.fit2732, FourierTube.Group13.fit2733]

/-- Each full affine enclosure of Group13 is equivalent to an admissible phase at the released SC175 radii. -/
theorem placed (i : Fin 4) : Placed (Group13.records.get i).2.val := by
  apply placed_of_fit _ (fit i) (Group13.records.get i).2.property
  fin_cases i
  · exact FourierTube.Group13.valid2730
  · exact FourierTube.Group13.valid2731
  · exact FourierTube.Group13.valid2732
  · exact FourierTube.Group13.valid2733

/-- The four original Group13 enclosures inherit the physical SC175 exclusion from its published roots. -/
theorem excludes (roots : RootChecks) (i : Fin 4) :
    let s := (Group13.records.get i).2.val
    ∀ (Q : RMat6) (N : Matrix I6 I6 ℤ) (w : Fin 4 → ℝ), wnorm w ≤ s.radius →
      frob (Q-center s-tang (dirs s) w-wind N) ≤ s.normal → ¬ QuartetEdge (phaseMat Q) :=
  exclude_placed (UpperPairs.quartet_of_cover AuditCover.parameter_check
    (AuditCover.covered_at_bars roots)) _ (placed i)

/-- The checked exclusion is on the exact entry used by each of the four original charts. -/
theorem chart_excludes (roots : RootChecks) (i : Fin 4) :
    (MUB6Joint.MixedFourier.ChartRows.Group13.rows.get i).AffineExclusion := by
  have entry : (MUB6Joint.MixedFourier.ChartRows.Group13.rows.get i).entry = Group13.records.get i := by
    fin_cases i <;> rfl
  unfold SourceRow.AffineExclusion
  rw [entry]
  exact excludes roots i

#print axioms placed
#print axioms excludes
#print axioms chart_excludes
run_cmd do
  for name in #[``placed, ``excludes, ``chart_excludes] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.SourceTube.Group13Placed
