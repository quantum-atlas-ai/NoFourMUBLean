import MUB6Joint.Mixed.VerifiedT0Data
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierT0.Seed2649
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2649.Tables
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms
import MUB6Joint.Mixed.ChartRows.Group01
import MUB6Joint.Mixed.ChartRows.Group09
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000

namespace MUB6Joint.MixedFourier.AffineCaps.Seed2649
open MUB6Joint.MixedFourier.ChartRows
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer.Shard2649to2650

/-- The original cap 11 of seed 2649 uses the published target 2716. -/
theorem cap11 : CheckedT0 Group01.row2649 Group09.row2716
    (Seed2649.caps 11) row2649cap11 := by
  refine ⟨row2649cap11_valid, ?_, ?_, ?_⟩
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

/-- The original cap 27 of seed 2649 uses the published target 2714. -/
theorem cap27 : CheckedT0 Group01.row2649 Group09.row2714
    (Seed2649.caps 27) row2649cap27 := by
  refine ⟨row2649cap27_valid, ?_, ?_, ?_⟩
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

/-- The original cap 108 of seed 2649 uses the published target 2716. -/
theorem cap108 : CheckedT0 Group01.row2649 Group09.row2716
    (Seed2649.caps 108) row2649cap108 := by
  refine ⟨row2649cap108_valid, ?_, ?_, ?_⟩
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
  for thm in #[``cap11, ``cap27, ``cap108] do
    for ax in ← Lean.collectAxioms thm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.AffineCaps.Seed2649
