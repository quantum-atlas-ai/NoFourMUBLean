import MUB6Joint.Mixed.VerifiedT0Data
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierT0.Seed2717
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2717.Tables
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms
import MUB6Joint.Mixed.ChartRows.Group00
import MUB6Joint.Mixed.ChartRows.Group04
import MUB6Joint.Mixed.ChartRows.Group05
import MUB6Joint.Mixed.ChartRows.Group09
import MUB6Joint.Mixed.ChartRows.Group10
import MUB6Joint.Mixed.ChartRows.Group11
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000

namespace MUB6Joint.MixedFourier.AffineCaps.Seed2717
open MUB6Joint.MixedFourier.ChartRows
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer.Shard2717to2718

/-- The original cap 2 of seed 2717 uses the published target 2719. -/
theorem cap2 : CheckedT0 Group09.row2717 Group10.row2719
    (Seed2717.caps 2) row2717cap2 := by
  refine ⟨row2717cap2_valid, ?_, ?_, ?_⟩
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

/-- The original cap 4 of seed 2717 uses the published target 2683. -/
theorem cap4 : CheckedT0 Group09.row2717 Group04.row2683
    (Seed2717.caps 4) row2717cap4 := by
  refine ⟨row2717cap4_valid, ?_, ?_, ?_⟩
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

/-- The original cap 9 of seed 2717 uses the published target 2722. -/
theorem cap9 : CheckedT0 Group09.row2717 Group11.row2722
    (Seed2717.caps 9) row2717cap9 := by
  refine ⟨row2717cap9_valid, ?_, ?_, ?_⟩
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

/-- The original cap 12 of seed 2717 uses the published target 2689. -/
theorem cap12 : CheckedT0 Group09.row2717 Group05.row2689
    (Seed2717.caps 12) row2717cap12 := by
  refine ⟨row2717cap12_valid, ?_, ?_, ?_⟩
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

/-- The original cap 15 of seed 2717 uses the published target 2634. -/
theorem cap15 : CheckedT0 Group09.row2717 Group00.row2634
    (Seed2717.caps 15) row2717cap15 := by
  refine ⟨row2717cap15_valid, ?_, ?_, ?_⟩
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
  for thm in #[``cap2, ``cap4, ``cap9, ``cap12, ``cap15] do
    for ax in ← Lean.collectAxioms thm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.AffineCaps.Seed2717
