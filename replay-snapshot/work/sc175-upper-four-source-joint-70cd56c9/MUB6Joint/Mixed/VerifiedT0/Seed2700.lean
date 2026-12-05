import MUB6Joint.Mixed.VerifiedT0Data
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierT0.Seed2700
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2700.Tables
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms
import MUB6Joint.Mixed.ChartRows.Group00
import MUB6Joint.Mixed.ChartRows.Group02
import MUB6Joint.Mixed.ChartRows.Group03
import MUB6Joint.Mixed.ChartRows.Group04
import MUB6Joint.Mixed.ChartRows.Group06
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000

namespace MUB6Joint.MixedFourier.AffineCaps.Seed2700
open MUB6Joint.MixedFourier.ChartRows
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer.Shard2700to2701

/-- The original cap 1 of seed 2700 uses the published target 2677. -/
theorem cap1 : CheckedT0 Group06.row2700 Group03.row2677
    (Seed2700.caps 1) row2700cap1 := by
  refine ⟨row2700cap1_valid, ?_, ?_, ?_⟩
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

/-- The original cap 9 of seed 2700 uses the published target 2598. -/
theorem cap9 : CheckedT0 Group06.row2700 Group00.row2598
    (Seed2700.caps 9) row2700cap9 := by
  refine ⟨row2700cap9_valid, ?_, ?_, ?_⟩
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

/-- The original cap 10 of seed 2700 uses the published target 2687. -/
theorem cap10 : CheckedT0 Group06.row2700 Group04.row2687
    (Seed2700.caps 10) row2700cap10 := by
  refine ⟨row2700cap10_valid, ?_, ?_, ?_⟩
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

/-- The original cap 11 of seed 2700 uses the published target 2693. -/
theorem cap11 : CheckedT0 Group06.row2700 Group06.row2693
    (Seed2700.caps 11) row2700cap11 := by
  refine ⟨row2700cap11_valid, ?_, ?_, ?_⟩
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

/-- The original cap 12 of seed 2700 uses the published target 2670. -/
theorem cap12 : CheckedT0 Group06.row2700 Group02.row2670
    (Seed2700.caps 12) row2700cap12 := by
  refine ⟨row2700cap12_valid, ?_, ?_, ?_⟩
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

/-- The original cap 26 of seed 2700 uses the published target 2677. -/
theorem cap26 : CheckedT0 Group06.row2700 Group03.row2677
    (Seed2700.caps 26) row2700cap26 := by
  refine ⟨row2700cap26_valid, ?_, ?_, ?_⟩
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

/-- The original cap 27 of seed 2700 uses the published target 2677. -/
theorem cap27 : CheckedT0 Group06.row2700 Group03.row2677
    (Seed2700.caps 27) row2700cap27 := by
  refine ⟨row2700cap27_valid, ?_, ?_, ?_⟩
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

/-- The original cap 29 of seed 2700 uses the published target 2677. -/
theorem cap29 : CheckedT0 Group06.row2700 Group03.row2677
    (Seed2700.caps 29) row2700cap29 := by
  refine ⟨row2700cap29_valid, ?_, ?_, ?_⟩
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

/-- The original cap 35 of seed 2700 uses the published target 2677. -/
theorem cap35 : CheckedT0 Group06.row2700 Group03.row2677
    (Seed2700.caps 35) row2700cap35 := by
  refine ⟨row2700cap35_valid, ?_, ?_, ?_⟩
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
  for thm in #[``cap1, ``cap9, ``cap10, ``cap11, ``cap12, ``cap26, ``cap27, ``cap29, ``cap35] do
    for ax in ← Lean.collectAxioms thm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.AffineCaps.Seed2700
