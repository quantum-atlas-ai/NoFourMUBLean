import MUB6Joint.Mixed.VerifiedT0Data
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierT0.Seed2666
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2666.Tables
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms
import MUB6Joint.Mixed.ChartRows.Group00
import MUB6Joint.Mixed.ChartRows.Group01
import MUB6Joint.Mixed.ChartRows.Group02
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000

namespace MUB6Joint.MixedFourier.AffineCaps.Seed2666
open MUB6Joint.MixedFourier.ChartRows
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer.Shard2666to2667

/-- The original cap 1 of seed 2666 uses the published target 2656. -/
theorem cap1 : CheckedT0 Group02.row2666 Group01.row2656
    (Seed2666.caps 1) row2666cap1 := by
  refine ⟨row2666cap1_valid, ?_, ?_, ?_⟩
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

/-- The original cap 2 of seed 2666 uses the published target 2634. -/
theorem cap2 : CheckedT0 Group02.row2666 Group00.row2634
    (Seed2666.caps 2) row2666cap2 := by
  refine ⟨row2666cap2_valid, ?_, ?_, ?_⟩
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

/-- The original cap 37 of seed 2666 uses the published target 2634. -/
theorem cap37 : CheckedT0 Group02.row2666 Group00.row2634
    (Seed2666.caps 37) row2666cap37 := by
  refine ⟨row2666cap37_valid, ?_, ?_, ?_⟩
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

/-- The original cap 50 of seed 2666 uses the published target 2634. -/
theorem cap50 : CheckedT0 Group02.row2666 Group00.row2634
    (Seed2666.caps 50) row2666cap50 := by
  refine ⟨row2666cap50_valid, ?_, ?_, ?_⟩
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
  for thm in #[``cap1, ``cap2, ``cap37, ``cap50] do
    for ax in ← Lean.collectAxioms thm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.AffineCaps.Seed2666
