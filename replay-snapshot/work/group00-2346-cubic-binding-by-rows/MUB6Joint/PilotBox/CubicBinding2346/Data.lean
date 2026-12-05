import MUB6Joint.PilotBox.CubicPredictor
import MUB6Joint.PilotBox.TensorEnclosures
import MUB6Joint.PilotBox.QuadraticPhysical2346
import MUB6Joint.PilotBox.ProjectedCubic2346
import MUB6Joint.PilotBox.TangentArithmetic2346
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.CubicBinding2346
open Matrix TangentArithmetic CubicPredictor TensorColumns
open QatlibOpenQuestions.MUB6.SeedAtlas QatlibOpenQuestions.MUB6.FourierSeedReuse
open GramVariation (delta)
open DirectDifference (centerProducts)
open ProjectedPredictor (projected)
open PhysicalNormalMap (Parameters)
open FirstOrderGram (horizontalDirection)
open PhysicalTensorChannel (sample)
open PhysicalTensorMap (signed)
open TensorEnclosures (Term)

abbrev src := MUB6Joint.PilotBox.Seed2346.tables
abbrev B := TangentArithmetic.Seed2346.inverse
abbrev frame := Group00.seed2346.frame
abbrev u := TangentArithmetic.corrected frame Group00FrameData.frame2346
abbrev q := QuadraticPhysical2346.grid
abbrev du := correctedScale frame
abbrev dq := QuadraticPhysical2346.den

def mixedTerm : Term 64 := ⟨signed 2 (mixedProducts u q),sample 2,du*dq⟩
def pureTerm : Term 64 := ⟨signed 3 (pureProducts u),sample 3,du*(du*du)⟩
def terms : Fin 4 → Term 64 :=
  ![mixedTerm,mixedTerm.reindex (cubePerm 4 swap),mixedTerm.reindex (cubePerm 4 cycle),pureTerm]
abbrev dm := ProjectedTensorBox.scale mixedTerm.den
abbrev dp := ProjectedTensorBox.scale pureTerm.den
def factors : Fin 4 → ℤ := ![dp,dp,dp,dm]

theorem domain : ∀ t, 0 < (terms t).den := by decide +kernel
theorem denominators : ∀ t, ProjectedTensorBox.scale (terms t).den * factors t = dm*dp := by
  decide +kernel

/-- Exact integer binding of one cubic midpoint and width. -/
abbrev EntryMatches (i : Fin 21) (j : Fin 64) : Prop :=
    (∑ t, ProjectedTensorBox.midpoint src B (terms t).products (terms t).sample i j * factors t) *
      ProjectedCubic2346.scale = ProjectedCubic2346.midpoint i j * (dm*dp) ∧
    (∑ t, ProjectedTensorBox.width src B (terms t).products (terms t).sample i j * factors t) *
      ProjectedCubic2346.scale = ProjectedCubic2346.width i j * (dm*dp)

end MUB6Joint.PilotBox.CubicBinding2346
