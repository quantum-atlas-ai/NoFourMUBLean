import MUB6Joint.Mixed.VerifiedT0Data
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierT0.Seed2709
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2709.Tables
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms
import MUB6Joint.Mixed.ChartRows.Group04
import MUB6Joint.Mixed.ChartRows.Group08
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000

namespace MUB6Joint.MixedFourier.AffineCaps.Seed2709
open MUB6Joint.MixedFourier.ChartRows
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer.Shard2709to2710

/-- The original cap 9 of seed 2709 uses the published target 2685. -/
theorem cap9 : CheckedT0 Group08.row2709 Group04.row2685
    (Seed2709.caps 9) row2709cap9 := by
  refine ⟨row2709cap9_valid, ?_, ?_, ?_⟩
  · unfold NamesCap
    decide +kernel
  all_goals
    constructor
    · decide +kernel
    · intro a
      fin_cases a <;> decide +kernel
    · intro a b
      fin_cases a <;> fin_cases b <;> decide +kernel
    · decide +kernel

run_cmd do
  for thm in #[``cap9] do
    for ax in ← Lean.collectAxioms thm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.AffineCaps.Seed2709
