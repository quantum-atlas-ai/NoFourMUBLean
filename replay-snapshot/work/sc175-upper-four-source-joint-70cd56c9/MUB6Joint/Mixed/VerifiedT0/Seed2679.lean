import MUB6Joint.Mixed.VerifiedT0Data
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierT0.Seed2679
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2679.Tables
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms
import MUB6Joint.Mixed.ChartRows.Group00
import MUB6Joint.Mixed.ChartRows.Group02
import MUB6Joint.Mixed.ChartRows.Group03
import MUB6Joint.Mixed.ChartRows.Group04
import MUB6Joint.Mixed.ChartRows.Group05
import MUB6Joint.Mixed.ChartRows.Group06
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000

namespace MUB6Joint.MixedFourier.AffineCaps.Seed2679
open MUB6Joint.MixedFourier.ChartRows
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer.Shard2679to2680

/-- The original cap 0 of seed 2679 uses the published target 2670. -/
theorem cap0 : CheckedT0 Group03.row2679 Group02.row2670
    (Seed2679.caps 0) row2679cap0 := by
  refine ⟨row2679cap0_valid, ?_, ?_, ?_⟩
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

/-- The original cap 3 of seed 2679 uses the published target 2693. -/
theorem cap3 : CheckedT0 Group03.row2679 Group06.row2693
    (Seed2679.caps 3) row2679cap3 := by
  refine ⟨row2679cap3_valid, ?_, ?_, ?_⟩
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

/-- The original cap 4 of seed 2679 uses the published target 2598. -/
theorem cap4 : CheckedT0 Group03.row2679 Group00.row2598
    (Seed2679.caps 4) row2679cap4 := by
  refine ⟨row2679cap4_valid, ?_, ?_, ?_⟩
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

/-- The original cap 5 of seed 2679 uses the published target 2688. -/
theorem cap5 : CheckedT0 Group03.row2679 Group05.row2688
    (Seed2679.caps 5) row2679cap5 := by
  refine ⟨row2679cap5_valid, ?_, ?_, ?_⟩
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

/-- The original cap 6 of seed 2679 uses the published target 2687. -/
theorem cap6 : CheckedT0 Group03.row2679 Group04.row2687
    (Seed2679.caps 6) row2679cap6 := by
  refine ⟨row2679cap6_valid, ?_, ?_, ?_⟩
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

/-- The original cap 30 of seed 2679 uses the published target 2670. -/
theorem cap30 : CheckedT0 Group03.row2679 Group02.row2670
    (Seed2679.caps 30) row2679cap30 := by
  refine ⟨row2679cap30_valid, ?_, ?_, ?_⟩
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
  for thm in #[``cap0, ``cap3, ``cap4, ``cap5, ``cap6, ``cap30] do
    for ax in ← Lean.collectAxioms thm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.AffineCaps.Seed2679
