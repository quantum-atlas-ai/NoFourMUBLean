import MUB6Joint.PilotBox.MixedChannelData2634
import MUB6Joint.PilotBox.ProjectionChannels
import MUB6Joint.PilotBox.MixedCoefficient
import MUB6Joint.PilotBox.TangentArithmetic2634
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace MUB6Joint.PilotBox.MixedChannelCheck2634
open TangentArithmetic MixedChannelData2634
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open QatlibOpenQuestions.MUB6.SeedAtlas.NormalBasis (expanded)

abbrev source := MUB6Joint.PilotBox.Seed2634.tables
abbrev tangentGrid := corrected Group00.seed2634.frame Group00FrameData.frame2634
abbrev product := MixedCoefficient.numerators tangentGrid expanded
abbrev channel := MixedCoefficient.quarter

/-- The literal grid is exactly the centered correction used by the real chart. -/
def packed : Grid 4 := fun i k j => entry tangentData (i.val*6+k.val) j.val

/-- The packed grid is the same corrected horizontal tangent used by the chart. -/
theorem grid_eq : tangentGrid = packed := by
  funext i k j
  revert j
  fin_cases i <;> fin_cases k <;> decide +kernel

private theorem product_eq : product = MixedCoefficient.numerators packed expanded := by
  change MixedCoefficient.numerators tangentGrid expanded = _
  rw [grid_eq]

/-- The integer midpoint lemma binds the physical center before projection. -/
theorem mid_eq (p : Fin 30) (j : Fin 84) :
    ProjectionChannels.rowMid source product channel p j = entry midpointData p.val j.val := by
  rw [product_eq]
  revert j
  fin_cases p <;> decide +kernel

/-- The integer outward radius agrees with the physical channel calculation. -/
theorem width_eq (p : Fin 30) (j : Fin 84) :
    ProjectionChannels.rowWidth source product channel p j = entry widthData p.val j.val := by
  rw [product_eq]
  revert j
  fin_cases p <;> decide +kernel

#print axioms mid_eq
#print axioms width_eq
run_cmd do
  for decl in [``mid_eq, ``width_eq] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.MixedChannelCheck2634
