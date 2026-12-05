import MUB6Joint.Mixed.VerifiedT0Data
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierT0.Seed2677
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2677.Tables
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms
import MUB6Joint.Mixed.ChartRows.Group00
import MUB6Joint.Mixed.ChartRows.Group02
import MUB6Joint.Mixed.ChartRows.Group03
import MUB6Joint.Mixed.ChartRows.Group04
import MUB6Joint.Mixed.ChartRows.Group06
import MUB6Joint.Mixed.ChartRows.Group11
import MUB6Joint.Mixed.ChartRows.Group12
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000

namespace MUB6Joint.MixedFourier.AffineCaps.Seed2677
open MUB6Joint.MixedFourier.ChartRows
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer.Shard2677to2678

/-- The original cap 1 of seed 2677 uses the published target 2700. -/
theorem cap1 : CheckedT0 Group03.row2677 Group06.row2700
    (Seed2677.caps 1) row2677cap1 := by
  refine ⟨row2677cap1_valid, ?_, ?_, ?_⟩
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

/-- The original cap 2 of seed 2677 uses the published target 2670. -/
theorem cap2 : CheckedT0 Group03.row2677 Group02.row2670
    (Seed2677.caps 2) row2677cap2 := by
  refine ⟨row2677cap2_valid, ?_, ?_, ?_⟩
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

/-- The original cap 4 of seed 2677 uses the published target 2724. -/
theorem cap4 : CheckedT0 Group03.row2677 Group11.row2724
    (Seed2677.caps 4) row2677cap4 := by
  refine ⟨row2677cap4_valid, ?_, ?_, ?_⟩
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

/-- The original cap 5 of seed 2677 uses the published target 2687. -/
theorem cap5 : CheckedT0 Group03.row2677 Group04.row2687
    (Seed2677.caps 5) row2677cap5 := by
  refine ⟨row2677cap5_valid, ?_, ?_, ?_⟩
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

/-- The original cap 7 of seed 2677 uses the published target 2726. -/
theorem cap7 : CheckedT0 Group03.row2677 Group12.row2726
    (Seed2677.caps 7) row2677cap7 := by
  refine ⟨row2677cap7_valid, ?_, ?_, ?_⟩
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

/-- The original cap 10 of seed 2677 uses the published target 2693. -/
theorem cap10 : CheckedT0 Group03.row2677 Group06.row2693
    (Seed2677.caps 10) row2677cap10 := by
  refine ⟨row2677cap10_valid, ?_, ?_, ?_⟩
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

/-- The original cap 15 of seed 2677 uses the published target 2598. -/
theorem cap15 : CheckedT0 Group03.row2677 Group00.row2598
    (Seed2677.caps 15) row2677cap15 := by
  refine ⟨row2677cap15_valid, ?_, ?_, ?_⟩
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
  for thm in #[``cap1, ``cap2, ``cap4, ``cap5, ``cap7, ``cap10, ``cap15] do
    for ax in ← Lean.collectAxioms thm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.AffineCaps.Seed2677
