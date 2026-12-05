import MUB6Joint.Mixed.ChartRows.Group00
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.MixedFourier.Pilot
open NoFourMUBs.SeedAtlas
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- The complete parameter chart attached to each original Group00 enclosure. -/
def chart (i : Fin 4) : SourceRow := ChartRows.Group00.rows.get i

/-- The chart carries exactly the corresponding original checked phase witness and source identifier. -/
theorem entry_at (i : Fin 4) : (chart i).entry = Group00.records.get i := by
  fin_cases i <;> rfl

/-- C1 for the specific original parameter map, orientation, and affine enclosure. -/
abbrev MatchedChart (i : Fin 4) : Prop := (chart i).Matched

/-- Insert the Fourier exclusion into this chart, retaining its full matched-representative condition. -/
noncomputable def seed (i : Fin 4) (x : XExclusion (7/40)) (c1 : MatchedChart i) : Mixed.SeedBallCert :=
  (chart i).install x c1

#print axioms seed
run_cmd do
  for decl in #[``entry_at, ``seed] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"
end MUB6Joint.MixedFourier.Pilot
