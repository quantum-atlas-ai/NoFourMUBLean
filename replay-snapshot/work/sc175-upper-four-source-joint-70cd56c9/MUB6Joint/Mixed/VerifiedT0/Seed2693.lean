import MUB6Joint.Mixed.VerifiedT0Data
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierT0.Seed2693
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2693.Tables
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms
import MUB6Joint.Mixed.ChartRows.Group02
import MUB6Joint.Mixed.ChartRows.Group03
import MUB6Joint.Mixed.ChartRows.Group04
import MUB6Joint.Mixed.ChartRows.Group05
import MUB6Joint.Mixed.ChartRows.Group06
import MUB6Joint.Mixed.ChartRows.Group10
import MUB6Joint.Mixed.ChartRows.Group12
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000

namespace MUB6Joint.MixedFourier.AffineCaps.Seed2693
open MUB6Joint.MixedFourier.ChartRows
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer.Shard2693to2694

/-- The original cap 0 of seed 2693 uses the published target 2687. -/
theorem cap0 : CheckedT0 Group06.row2693 Group04.row2687
    (Seed2693.caps 0) row2693cap0 := by
  refine ⟨row2693cap0_valid, ?_, ?_, ?_⟩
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

/-- The original cap 1 of seed 2693 uses the published target 2670. -/
theorem cap1 : CheckedT0 Group06.row2693 Group02.row2670
    (Seed2693.caps 1) row2693cap1 := by
  refine ⟨row2693cap1_valid, ?_, ?_, ?_⟩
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

/-- The original cap 2 of seed 2693 uses the published target 2679. -/
theorem cap2 : CheckedT0 Group06.row2693 Group03.row2679
    (Seed2693.caps 2) row2693cap2 := by
  refine ⟨row2693cap2_valid, ?_, ?_, ?_⟩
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

/-- The original cap 3 of seed 2693 uses the published target 2677. -/
theorem cap3 : CheckedT0 Group06.row2693 Group03.row2677
    (Seed2693.caps 3) row2693cap3 := by
  refine ⟨row2693cap3_valid, ?_, ?_, ?_⟩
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

/-- The original cap 5 of seed 2693 uses the published target 2720. -/
theorem cap5 : CheckedT0 Group06.row2693 Group10.row2720
    (Seed2693.caps 5) row2693cap5 := by
  refine ⟨row2693cap5_valid, ?_, ?_, ?_⟩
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

/-- The original cap 6 of seed 2693 uses the published target 2688. -/
theorem cap6 : CheckedT0 Group06.row2693 Group05.row2688
    (Seed2693.caps 6) row2693cap6 := by
  refine ⟨row2693cap6_valid, ?_, ?_, ?_⟩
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

/-- The original cap 46 of seed 2693 uses the published target 2687. -/
theorem cap46 : CheckedT0 Group06.row2693 Group04.row2687
    (Seed2693.caps 46) row2693cap46 := by
  refine ⟨row2693cap46_valid, ?_, ?_, ?_⟩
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

/-- The original cap 50 of seed 2693 uses the published target 2726. -/
theorem cap50 : CheckedT0 Group06.row2693 Group12.row2726
    (Seed2693.caps 50) row2693cap50 := by
  refine ⟨row2693cap50_valid, ?_, ?_, ?_⟩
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
  for thm in #[``cap0, ``cap1, ``cap2, ``cap3, ``cap5, ``cap6, ``cap46, ``cap50] do
    for ax in ← Lean.collectAxioms thm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.AffineCaps.Seed2693
