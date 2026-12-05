import MUB6Joint.Mixed.VerifiedT0Data
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierT0.Seed2687
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2687.Tables
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms
import MUB6Joint.Mixed.ChartRows.Group02
import MUB6Joint.Mixed.ChartRows.Group03
import MUB6Joint.Mixed.ChartRows.Group04
import MUB6Joint.Mixed.ChartRows.Group06
import MUB6Joint.Mixed.ChartRows.Group12
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000

namespace MUB6Joint.MixedFourier.AffineCaps.Seed2687
open MUB6Joint.MixedFourier.ChartRows
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer.Shard2687to2688

/-- The original cap 0 of seed 2687 uses the published target 2726. -/
theorem cap0 : CheckedT0 Group04.row2687 Group12.row2726
    (Seed2687.caps 0) row2687cap0 := by
  refine ⟨row2687cap0_valid, ?_, ?_, ?_⟩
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

/-- The original cap 1 of seed 2687 uses the published target 2670. -/
theorem cap1 : CheckedT0 Group04.row2687 Group02.row2670
    (Seed2687.caps 1) row2687cap1 := by
  refine ⟨row2687cap1_valid, ?_, ?_, ?_⟩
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

/-- The original cap 2 of seed 2687 uses the published target 2693. -/
theorem cap2 : CheckedT0 Group04.row2687 Group06.row2693
    (Seed2687.caps 2) row2687cap2 := by
  refine ⟨row2687cap2_valid, ?_, ?_, ?_⟩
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

/-- The original cap 8 of seed 2687 uses the published target 2677. -/
theorem cap8 : CheckedT0 Group04.row2687 Group03.row2677
    (Seed2687.caps 8) row2687cap8 := by
  refine ⟨row2687cap8_valid, ?_, ?_, ?_⟩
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

/-- The original cap 31 of seed 2687 uses the published target 2679. -/
theorem cap31 : CheckedT0 Group04.row2687 Group03.row2679
    (Seed2687.caps 31) row2687cap31 := by
  refine ⟨row2687cap31_valid, ?_, ?_, ?_⟩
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

/-- The original cap 42 of seed 2687 uses the published target 2726. -/
theorem cap42 : CheckedT0 Group04.row2687 Group12.row2726
    (Seed2687.caps 42) row2687cap42 := by
  refine ⟨row2687cap42_valid, ?_, ?_, ?_⟩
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

/-- The original cap 56 of seed 2687 uses the published target 2693. -/
theorem cap56 : CheckedT0 Group04.row2687 Group06.row2693
    (Seed2687.caps 56) row2687cap56 := by
  refine ⟨row2687cap56_valid, ?_, ?_, ?_⟩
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

/-- The original cap 82 of seed 2687 uses the published target 2670. -/
theorem cap82 : CheckedT0 Group04.row2687 Group02.row2670
    (Seed2687.caps 82) row2687cap82 := by
  refine ⟨row2687cap82_valid, ?_, ?_, ?_⟩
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
  for thm in #[``cap0, ``cap1, ``cap2, ``cap8, ``cap31, ``cap42, ``cap56, ``cap82] do
    for ax in ← Lean.collectAxioms thm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.AffineCaps.Seed2687
