import MUB6Joint.Mixed.VerifiedT0Data
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierT0.Seed2721
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2721.Tables
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms
import MUB6Joint.Mixed.ChartRows.Group07
import MUB6Joint.Mixed.ChartRows.Group10
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000

namespace MUB6Joint.MixedFourier.AffineCaps.Seed2721
open MUB6Joint.MixedFourier.ChartRows
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer.Shard2721to2722

/-- The original cap 2 of seed 2721 uses the published target 2703. -/
theorem cap2 : CheckedT0 Group10.row2721 Group07.row2703
    (Seed2721.caps 2) row2721cap2 := by
  refine ⟨row2721cap2_valid, ?_, ?_, ?_⟩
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

/-- The original cap 8 of seed 2721 uses the published target 2708. -/
theorem cap8 : CheckedT0 Group10.row2721 Group07.row2708
    (Seed2721.caps 8) row2721cap8 := by
  refine ⟨row2721cap8_valid, ?_, ?_, ?_⟩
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
  for thm in #[``cap2, ``cap8] do
    for ax in ← Lean.collectAxioms thm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.AffineCaps.Seed2721
