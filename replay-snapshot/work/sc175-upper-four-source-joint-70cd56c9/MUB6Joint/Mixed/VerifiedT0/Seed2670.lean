import MUB6Joint.Mixed.VerifiedT0Data
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierT0.Seed2670
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2670.Tables
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms
import MUB6Joint.Mixed.ChartRows.Group00
import MUB6Joint.Mixed.ChartRows.Group02
import MUB6Joint.Mixed.ChartRows.Group03
import MUB6Joint.Mixed.ChartRows.Group04
import MUB6Joint.Mixed.ChartRows.Group06
import MUB6Joint.Mixed.ChartRows.Group10
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000

namespace MUB6Joint.MixedFourier.AffineCaps.Seed2670
open MUB6Joint.MixedFourier.ChartRows
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer.Shard2670to2671

/-- The original cap 0 of seed 2670 uses the published target 2720. -/
theorem cap0 : CheckedT0 Group02.row2670 Group10.row2720
    (Seed2670.caps 0) row2670cap0 := by
  refine ⟨row2670cap0_valid, ?_, ?_, ?_⟩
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

/-- The original cap 1 of seed 2670 uses the published target 2677. -/
theorem cap1 : CheckedT0 Group02.row2670 Group03.row2677
    (Seed2670.caps 1) row2670cap1 := by
  refine ⟨row2670cap1_valid, ?_, ?_, ?_⟩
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

/-- The original cap 3 of seed 2670 uses the published target 2687. -/
theorem cap3 : CheckedT0 Group02.row2670 Group04.row2687
    (Seed2670.caps 3) row2670cap3 := by
  refine ⟨row2670cap3_valid, ?_, ?_, ?_⟩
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

/-- The original cap 4 of seed 2670 uses the published target 2679. -/
theorem cap4 : CheckedT0 Group02.row2670 Group03.row2679
    (Seed2670.caps 4) row2670cap4 := by
  refine ⟨row2670cap4_valid, ?_, ?_, ?_⟩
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

/-- The original cap 5 of seed 2670 uses the published target 2693. -/
theorem cap5 : CheckedT0 Group02.row2670 Group06.row2693
    (Seed2670.caps 5) row2670cap5 := by
  refine ⟨row2670cap5_valid, ?_, ?_, ?_⟩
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

/-- The original cap 11 of seed 2670 uses the published target 2598. -/
theorem cap11 : CheckedT0 Group02.row2670 Group00.row2598
    (Seed2670.caps 11) row2670cap11 := by
  refine ⟨row2670cap11_valid, ?_, ?_, ?_⟩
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
  for thm in #[``cap0, ``cap1, ``cap3, ``cap4, ``cap5, ``cap11] do
    for ax in ← Lean.collectAxioms thm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.AffineCaps.Seed2670
