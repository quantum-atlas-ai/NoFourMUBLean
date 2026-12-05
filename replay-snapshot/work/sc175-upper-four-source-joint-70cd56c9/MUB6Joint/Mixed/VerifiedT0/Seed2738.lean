import MUB6Joint.Mixed.VerifiedT0Data
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierT0.Seed2738
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2738.Tables
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms
import MUB6Joint.Mixed.ChartRows.Group01
import MUB6Joint.Mixed.ChartRows.Group07
import MUB6Joint.Mixed.ChartRows.Group15
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000

namespace MUB6Joint.MixedFourier.AffineCaps.Seed2738
open MUB6Joint.MixedFourier.ChartRows
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer.Shard2738to2739

/-- The original cap 1 of seed 2738 uses the published target 2662. -/
theorem cap1 : CheckedT0 Group15.row2738 Group01.row2662
    (Seed2738.caps 1) row2738cap1 := by
  refine ⟨row2738cap1_valid, ?_, ?_, ?_⟩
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

/-- The original cap 12 of seed 2738 uses the published target 2706. -/
theorem cap12 : CheckedT0 Group15.row2738 Group07.row2706
    (Seed2738.caps 12) row2738cap12 := by
  refine ⟨row2738cap12_valid, ?_, ?_, ?_⟩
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
  for thm in #[``cap1, ``cap12] do
    for ax in ← Lean.collectAxioms thm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.AffineCaps.Seed2738
