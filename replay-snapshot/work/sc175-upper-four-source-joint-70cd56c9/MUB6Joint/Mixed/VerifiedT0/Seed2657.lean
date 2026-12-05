import MUB6Joint.Mixed.VerifiedT0Data
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierT0.Seed2657
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2657.Tables
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms
import MUB6Joint.Mixed.ChartRows.Group01
import MUB6Joint.Mixed.ChartRows.Group07
import MUB6Joint.Mixed.ChartRows.Group08
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000

namespace MUB6Joint.MixedFourier.AffineCaps.Seed2657
open MUB6Joint.MixedFourier.ChartRows
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer.Shard2657to2658

/-- The original cap 3 of seed 2657 uses the published target 2708. -/
theorem cap3 : CheckedT0 Group01.row2657 Group07.row2708
    (Seed2657.caps 3) row2657cap3 := by
  refine ⟨row2657cap3_valid, ?_, ?_, ?_⟩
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

/-- The original cap 5 of seed 2657 uses the published target 2711. -/
theorem cap5 : CheckedT0 Group01.row2657 Group08.row2711
    (Seed2657.caps 5) row2657cap5 := by
  refine ⟨row2657cap5_valid, ?_, ?_, ?_⟩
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
  for thm in #[``cap3, ``cap5] do
    for ax in ← Lean.collectAxioms thm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.AffineCaps.Seed2657
