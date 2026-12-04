import MUB6Joint.FirstBallChecks
import MUB6Joint.FirstArithmetic.Whole
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.AllRows
import Lean.Util.CollectAxioms

/-! The released first seed, consuming the concrete complete bin tree and physical graph. -/
set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.CertifiedFirstSeed
open Matrix Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.Step2 NoFourMUBs.StageC
open QatlibOpenQuestions.MUB6.Seed0Support
open QatlibOpenQuestions.MUB6.SeedAtlas Neighborhood.Seed0
open QatlibOpenQuestions.MUB6.SeedSide (rationalPoint)

/-- The first atlas seed with every field instantiated at its published inputs. -/
noncomputable def certified : SeedBallCert := FirstBallChecks.first Seed0Native.integer_checks all_rows

/-- A matched Hadamard anywhere in the published first ellipsoid cannot extend to four bases. -/
theorem excludes {K : Mat6} (had : Hadamard6.IsHadamard K) (w : Fin 4 → ℝ) (hw : wnorm w ≤ (originalRadius : ℝ))
    (matched : MatchedO 1 (seedOf (rationalPoint Center.Seed0.horizontalTheta +
      NormalGram.lift originalFrame *ᵥ w)) K) : ¬ QuartetEdge K :=
  FirstBallChecks.excludes Seed0Native.integer_checks all_rows had w hw matched

#print axioms excludes
run_cmd do
  for ax in ← Lean.collectAxioms ``excludes do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.CertifiedFirstSeed
