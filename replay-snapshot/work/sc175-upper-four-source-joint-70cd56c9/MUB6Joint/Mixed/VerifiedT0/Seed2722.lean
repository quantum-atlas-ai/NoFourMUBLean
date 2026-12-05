import MUB6Joint.Mixed.VerifiedT0Data
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierT0.Seed2722
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2722.Tables
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms
import MUB6Joint.Mixed.ChartRows.Group00
import MUB6Joint.Mixed.ChartRows.Group04
import MUB6Joint.Mixed.ChartRows.Group05
import MUB6Joint.Mixed.ChartRows.Group09
import MUB6Joint.Mixed.ChartRows.Group11
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000

namespace MUB6Joint.MixedFourier.AffineCaps.Seed2722
open MUB6Joint.MixedFourier.ChartRows
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer.Shard2722to2723

/-- The original cap 1 of seed 2722 uses the published target 2683. -/
theorem cap1 : CheckedT0 Group11.row2722 Group04.row2683
    (Seed2722.caps 1) row2722cap1 := by
  refine ⟨row2722cap1_valid, ?_, ?_, ?_⟩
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

/-- The original cap 3 of seed 2722 uses the published target 2717. -/
theorem cap3 : CheckedT0 Group11.row2722 Group09.row2717
    (Seed2722.caps 3) row2722cap3 := by
  refine ⟨row2722cap3_valid, ?_, ?_, ?_⟩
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

/-- The original cap 4 of seed 2722 uses the published target 2689. -/
theorem cap4 : CheckedT0 Group11.row2722 Group05.row2689
    (Seed2722.caps 4) row2722cap4 := by
  refine ⟨row2722cap4_valid, ?_, ?_, ?_⟩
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

/-- The original cap 9 of seed 2722 uses the published target 2690. -/
theorem cap9 : CheckedT0 Group11.row2722 Group05.row2690
    (Seed2722.caps 9) row2722cap9 := by
  refine ⟨row2722cap9_valid, ?_, ?_, ?_⟩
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

/-- The original cap 11 of seed 2722 uses the published target 2634. -/
theorem cap11 : CheckedT0 Group11.row2722 Group00.row2634
    (Seed2722.caps 11) row2722cap11 := by
  refine ⟨row2722cap11_valid, ?_, ?_, ?_⟩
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
  for thm in #[``cap1, ``cap3, ``cap4, ``cap9, ``cap11] do
    for ax in ← Lean.collectAxioms thm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.AffineCaps.Seed2722
