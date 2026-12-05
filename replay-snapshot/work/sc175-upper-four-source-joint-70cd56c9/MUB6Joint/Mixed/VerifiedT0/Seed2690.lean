import MUB6Joint.Mixed.VerifiedT0Data
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierT0.Seed2690
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2690.Tables
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms
import MUB6Joint.Mixed.ChartRows.Group00
import MUB6Joint.Mixed.ChartRows.Group01
import MUB6Joint.Mixed.ChartRows.Group04
import MUB6Joint.Mixed.ChartRows.Group05
import MUB6Joint.Mixed.ChartRows.Group06
import MUB6Joint.Mixed.ChartRows.Group11
import MUB6Joint.Mixed.ChartRows.Group12
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000

namespace MUB6Joint.MixedFourier.AffineCaps.Seed2690
open MUB6Joint.MixedFourier.ChartRows
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer.Shard2690to2691

/-- The original cap 2 of seed 2690 uses the published target 2656. -/
theorem cap2 : CheckedT0 Group05.row2690 Group01.row2656
    (Seed2690.caps 2) row2690cap2 := by
  refine ⟨row2690cap2_valid, ?_, ?_, ?_⟩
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

/-- The original cap 4 of seed 2690 uses the published target 2701. -/
theorem cap4 : CheckedT0 Group05.row2690 Group06.row2701
    (Seed2690.caps 4) row2690cap4 := by
  refine ⟨row2690cap4_valid, ?_, ?_, ?_⟩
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

/-- The original cap 6 of seed 2690 uses the published target 2634. -/
theorem cap6 : CheckedT0 Group05.row2690 Group00.row2634
    (Seed2690.caps 6) row2690cap6 := by
  refine ⟨row2690cap6_valid, ?_, ?_, ?_⟩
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

/-- The original cap 7 of seed 2690 uses the published target 2683. -/
theorem cap7 : CheckedT0 Group05.row2690 Group04.row2683
    (Seed2690.caps 7) row2690cap7 := by
  refine ⟨row2690cap7_valid, ?_, ?_, ?_⟩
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

/-- The original cap 13 of seed 2690 uses the published target 2725. -/
theorem cap13 : CheckedT0 Group05.row2690 Group11.row2725
    (Seed2690.caps 13) row2690cap13 := by
  refine ⟨row2690cap13_valid, ?_, ?_, ?_⟩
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

/-- The original cap 17 of seed 2690 uses the published target 2722. -/
theorem cap17 : CheckedT0 Group05.row2690 Group11.row2722
    (Seed2690.caps 17) row2690cap17 := by
  refine ⟨row2690cap17_valid, ?_, ?_, ?_⟩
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

/-- The original cap 24 of seed 2690 uses the published target 2728. -/
theorem cap24 : CheckedT0 Group05.row2690 Group12.row2728
    (Seed2690.caps 24) row2690cap24 := by
  refine ⟨row2690cap24_valid, ?_, ?_, ?_⟩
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

/-- The original cap 46 of seed 2690 uses the published target 2656. -/
theorem cap46 : CheckedT0 Group05.row2690 Group01.row2656
    (Seed2690.caps 46) row2690cap46 := by
  refine ⟨row2690cap46_valid, ?_, ?_, ?_⟩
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

/-- The original cap 65 of seed 2690 uses the published target 2725. -/
theorem cap65 : CheckedT0 Group05.row2690 Group11.row2725
    (Seed2690.caps 65) row2690cap65 := by
  refine ⟨row2690cap65_valid, ?_, ?_, ?_⟩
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
  for thm in #[``cap2, ``cap4, ``cap6, ``cap7, ``cap13, ``cap17, ``cap24, ``cap46, ``cap65] do
    for ax in ← Lean.collectAxioms thm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.AffineCaps.Seed2690
