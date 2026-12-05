import MUB6Joint.Mixed.VerifiedT0Data
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierT0.Seed2726
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2726.Tables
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

namespace MUB6Joint.MixedFourier.AffineCaps.Seed2726
open MUB6Joint.MixedFourier.ChartRows
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer.Shard2726to2727

/-- The original cap 1 of seed 2726 uses the published target 2687. -/
theorem cap1 : CheckedT0 Group12.row2726 Group04.row2687
    (Seed2726.caps 1) row2726cap1 := by
  refine ⟨row2726cap1_valid, ?_, ?_, ?_⟩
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

/-- The original cap 3 of seed 2726 uses the published target 2677. -/
theorem cap3 : CheckedT0 Group12.row2726 Group03.row2677
    (Seed2726.caps 3) row2726cap3 := by
  refine ⟨row2726cap3_valid, ?_, ?_, ?_⟩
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

/-- The original cap 10 of seed 2726 uses the published target 2693. -/
theorem cap10 : CheckedT0 Group12.row2726 Group06.row2693
    (Seed2726.caps 10) row2726cap10 := by
  refine ⟨row2726cap10_valid, ?_, ?_, ?_⟩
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

/-- The original cap 15 of seed 2726 uses the published target 2670. -/
theorem cap15 : CheckedT0 Group12.row2726 Group02.row2670
    (Seed2726.caps 15) row2726cap15 := by
  refine ⟨row2726cap15_valid, ?_, ?_, ?_⟩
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

/-- The original cap 43 of seed 2726 uses the published target 2677. -/
theorem cap43 : CheckedT0 Group12.row2726 Group03.row2677
    (Seed2726.caps 43) row2726cap43 := by
  refine ⟨row2726cap43_valid, ?_, ?_, ?_⟩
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
  for thm in #[``cap1, ``cap3, ``cap10, ``cap15, ``cap43] do
    for ax in ← Lean.collectAxioms thm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.AffineCaps.Seed2726
