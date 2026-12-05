import MUB6Joint.HintedBall
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PhysicalColoring
import Lean.Util.CollectAxioms

/-! Exclude a quartet on the released seed-zero ellipsoid using only its two outstanding finite replays. -/
set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.FirstBallChecks
open Matrix Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.Step2 NoFourMUBs.StageC
open QatlibOpenQuestions.MUB6.Seed0Support
open QatlibOpenQuestions.MUB6.SeedAtlas Neighborhood.Seed0
open QatlibOpenQuestions.MUB6.SeedSide (rationalPoint)

/-- The original positive-orientation ball, with all graph colors supplied by the proved source coloring. -/
noncomputable def first (checks : HintCover.Checks) (rows : RowRange 0 741) : SeedBallCert :=
  HintedBall.original checks rows PhysicalColoring.actual

/-- Every Hadamard matched completion in the actual seed-zero ellipsoid is excluded once the two finite replays pass. -/
theorem excludes (checks : HintCover.Checks) (rows : RowRange 0 741) {K : Mat6} (had : Hadamard6.IsHadamard K)
    (w : Fin 4 → ℝ) (hw : wnorm w ≤ (originalRadius : ℝ))
    (matched : MatchedO 1 (seedOf (rationalPoint Center.Seed0.horizontalTheta +
      NormalGram.lift originalFrame *ᵥ w)) K) : ¬ QuartetEdge K :=
  (first checks rows).excludes ⟨had,w,hw,matched⟩

#print axioms excludes
run_cmd do
  for ax in ← Lean.collectAxioms ``excludes do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.FirstBallChecks
