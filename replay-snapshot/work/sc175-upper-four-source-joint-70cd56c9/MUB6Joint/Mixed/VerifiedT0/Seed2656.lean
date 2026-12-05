import MUB6Joint.Mixed.VerifiedT0Data
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierT0.Seed2656
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2656.Tables
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms
import MUB6Joint.Mixed.ChartRows.Group00
import MUB6Joint.Mixed.ChartRows.Group01
import MUB6Joint.Mixed.ChartRows.Group02
import MUB6Joint.Mixed.ChartRows.Group04
import MUB6Joint.Mixed.ChartRows.Group05
import MUB6Joint.Mixed.ChartRows.Group06
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000

namespace MUB6Joint.MixedFourier.AffineCaps.Seed2656
open MUB6Joint.MixedFourier.ChartRows
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer.Shard2656to2657

/-- The original cap 0 of seed 2656 uses the published target 2701. -/
theorem cap0 : CheckedT0 Group01.row2656 Group06.row2701
    (Seed2656.caps 0) row2656cap0 := by
  refine ⟨row2656cap0_valid, ?_, ?_, ?_⟩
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

/-- The original cap 1 of seed 2656 uses the published target 2634. -/
theorem cap1 : CheckedT0 Group01.row2656 Group00.row2634
    (Seed2656.caps 1) row2656cap1 := by
  refine ⟨row2656cap1_valid, ?_, ?_, ?_⟩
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

/-- The original cap 2 of seed 2656 uses the published target 2690. -/
theorem cap2 : CheckedT0 Group01.row2656 Group05.row2690
    (Seed2656.caps 2) row2656cap2 := by
  refine ⟨row2656cap2_valid, ?_, ?_, ?_⟩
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

/-- The original cap 4 of seed 2656 uses the published target 2666. -/
theorem cap4 : CheckedT0 Group01.row2656 Group02.row2666
    (Seed2656.caps 4) row2656cap4 := by
  refine ⟨row2656cap4_valid, ?_, ?_, ?_⟩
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

/-- The original cap 8 of seed 2656 uses the published target 2683. -/
theorem cap8 : CheckedT0 Group01.row2656 Group04.row2683
    (Seed2656.caps 8) row2656cap8 := by
  refine ⟨row2656cap8_valid, ?_, ?_, ?_⟩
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

/-- The original cap 32 of seed 2656 uses the published target 2666. -/
theorem cap32 : CheckedT0 Group01.row2656 Group02.row2666
    (Seed2656.caps 32) row2656cap32 := by
  refine ⟨row2656cap32_valid, ?_, ?_, ?_⟩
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
  for thm in #[``cap0, ``cap1, ``cap2, ``cap4, ``cap8, ``cap32] do
    for ax in ← Lean.collectAxioms thm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.AffineCaps.Seed2656
