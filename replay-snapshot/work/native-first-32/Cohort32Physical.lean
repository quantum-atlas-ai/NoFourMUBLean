import MUB6Joint.FirstBallChecks
import MUB6Joint.Seed0Native.Cohort32
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.AllRows
import Lean.Util.CollectAxioms

/-! First seed from the complete physical graph and the 112 sub-tree decisions remaining after the checked cohort. -/
set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.Seed0Native.Cohort32.Physical
open Matrix Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.Step2 NoFourMUBs.StageC
open QatlibOpenQuestions.MUB6.Seed0Support
open QatlibOpenQuestions.MUB6.SeedAtlas Neighborhood.Seed0
open QatlibOpenQuestions.MUB6.SeedSide (rationalPoint)

/-- The published first seed once the remaining 112 arithmetic checks are supplied. -/
noncomputable def certified (rest : Remaining) : SeedBallCert := FirstBallChecks.first (all_checks rest) all_rows

/-- A matched Hadamard anywhere in the published first ellipsoid cannot extend to four bases. -/
theorem excludes (rest : Remaining) {K : Mat6} (had : Hadamard6.IsHadamard K) (w : Fin 4 → ℝ) (hw : wnorm w ≤ (originalRadius : ℝ))
    (matched : MatchedO 1 (seedOf (rationalPoint Center.Seed0.horizontalTheta +
      NormalGram.lift originalFrame *ᵥ w)) K) : ¬ QuartetEdge K :=
  FirstBallChecks.excludes (all_checks rest) all_rows had w hw matched

#print axioms excludes
run_cmd do
  for ax in ← Lean.collectAxioms ``excludes do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.Seed0Native.Cohort32.Physical
