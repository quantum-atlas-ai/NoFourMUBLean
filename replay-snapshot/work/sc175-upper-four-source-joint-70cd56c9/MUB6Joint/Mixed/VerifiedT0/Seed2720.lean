import MUB6Joint.Mixed.VerifiedT0Data
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierT0.Seed2720
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2720.Tables
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms
import MUB6Joint.Mixed.ChartRows.Group02
import MUB6Joint.Mixed.ChartRows.Group03
import MUB6Joint.Mixed.ChartRows.Group05
import MUB6Joint.Mixed.ChartRows.Group10
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000

namespace MUB6Joint.MixedFourier.AffineCaps.Seed2720
open MUB6Joint.MixedFourier.ChartRows
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer.Shard2720to2721

/-- The original cap 1 of seed 2720 uses the published target 2688. -/
theorem cap1 : CheckedT0 Group10.row2720 Group05.row2688
    (Seed2720.caps 1) row2720cap1 := by
  refine ⟨row2720cap1_valid, ?_, ?_, ?_⟩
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

/-- The original cap 2 of seed 2720 uses the published target 2670. -/
theorem cap2 : CheckedT0 Group10.row2720 Group02.row2670
    (Seed2720.caps 2) row2720cap2 := by
  refine ⟨row2720cap2_valid, ?_, ?_, ?_⟩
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

/-- The original cap 5 of seed 2720 uses the published target 2679. -/
theorem cap5 : CheckedT0 Group10.row2720 Group03.row2679
    (Seed2720.caps 5) row2720cap5 := by
  refine ⟨row2720cap5_valid, ?_, ?_, ?_⟩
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
  for thm in #[``cap1, ``cap2, ``cap5] do
    for ax in ← Lean.collectAxioms thm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.AffineCaps.Seed2720
