import MUB6Joint.Mixed.VerifiedT0Data
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierT0.Seed2680
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2680.Tables
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms
import MUB6Joint.Mixed.ChartRows.Group00
import MUB6Joint.Mixed.ChartRows.Group03
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000

namespace MUB6Joint.MixedFourier.AffineCaps.Seed2680
open MUB6Joint.MixedFourier.ChartRows
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer.Shard2680to2681

/-- The original cap 2 of seed 2680 uses the published target 2569. -/
theorem cap2 : CheckedT0 Group03.row2680 Group00.row2569
    (Seed2680.caps 2) row2680cap2 := by
  refine ⟨row2680cap2_valid, ?_, ?_, ?_⟩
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
  for thm in #[``cap2] do
    for ax in ← Lean.collectAxioms thm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.AffineCaps.Seed2680
