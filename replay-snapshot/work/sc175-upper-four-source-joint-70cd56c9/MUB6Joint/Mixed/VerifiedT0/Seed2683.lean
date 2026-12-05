import MUB6Joint.Mixed.VerifiedT0Data
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierT0.Seed2683
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2683.Tables
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms
import MUB6Joint.Mixed.ChartRows.Group00
import MUB6Joint.Mixed.ChartRows.Group04
import MUB6Joint.Mixed.ChartRows.Group05
import MUB6Joint.Mixed.ChartRows.Group06
import MUB6Joint.Mixed.ChartRows.Group09
import MUB6Joint.Mixed.ChartRows.Group11
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000

namespace MUB6Joint.MixedFourier.AffineCaps.Seed2683
open MUB6Joint.MixedFourier.ChartRows
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer.Shard2683to2684

/-- The original cap 2 of seed 2683 uses the published target 2690. -/
theorem cap2 : CheckedT0 Group04.row2683 Group05.row2690
    (Seed2683.caps 2) row2683cap2 := by
  refine ⟨row2683cap2_valid, ?_, ?_, ?_⟩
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

/-- The original cap 3 of seed 2683 uses the published target 2634. -/
theorem cap3 : CheckedT0 Group04.row2683 Group00.row2634
    (Seed2683.caps 3) row2683cap3 := by
  refine ⟨row2683cap3_valid, ?_, ?_, ?_⟩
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

/-- The original cap 4 of seed 2683 uses the published target 2717. -/
theorem cap4 : CheckedT0 Group04.row2683 Group09.row2717
    (Seed2683.caps 4) row2683cap4 := by
  refine ⟨row2683cap4_valid, ?_, ?_, ?_⟩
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

/-- The original cap 6 of seed 2683 uses the published target 2722. -/
theorem cap6 : CheckedT0 Group04.row2683 Group11.row2722
    (Seed2683.caps 6) row2683cap6 := by
  refine ⟨row2683cap6_valid, ?_, ?_, ?_⟩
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

/-- The original cap 8 of seed 2683 uses the published target 2725. -/
theorem cap8 : CheckedT0 Group04.row2683 Group11.row2725
    (Seed2683.caps 8) row2683cap8 := by
  refine ⟨row2683cap8_valid, ?_, ?_, ?_⟩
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

/-- The original cap 9 of seed 2683 uses the published target 2701. -/
theorem cap9 : CheckedT0 Group04.row2683 Group06.row2701
    (Seed2683.caps 9) row2683cap9 := by
  refine ⟨row2683cap9_valid, ?_, ?_, ?_⟩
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

/-- The original cap 31 of seed 2683 uses the published target 2690. -/
theorem cap31 : CheckedT0 Group04.row2683 Group05.row2690
    (Seed2683.caps 31) row2683cap31 := by
  refine ⟨row2683cap31_valid, ?_, ?_, ?_⟩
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

/-- The original cap 36 of seed 2683 uses the published target 2722. -/
theorem cap36 : CheckedT0 Group04.row2683 Group11.row2722
    (Seed2683.caps 36) row2683cap36 := by
  refine ⟨row2683cap36_valid, ?_, ?_, ?_⟩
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

/-- The original cap 38 of seed 2683 uses the published target 2634. -/
theorem cap38 : CheckedT0 Group04.row2683 Group00.row2634
    (Seed2683.caps 38) row2683cap38 := by
  refine ⟨row2683cap38_valid, ?_, ?_, ?_⟩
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
  for thm in #[``cap2, ``cap3, ``cap4, ``cap6, ``cap8, ``cap9, ``cap31, ``cap36, ``cap38] do
    for ax in ← Lean.collectAxioms thm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.AffineCaps.Seed2683
