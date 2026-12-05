import MUB6Joint.PilotBox.FactoredTensorEnclosures
import MUB6Joint.PilotBox.CubicChannelData2346
import MUB6Joint.PilotBox.MixedChannelCheck2346
import MUB6Joint.PilotBox.PackedQuadratic2346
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

namespace MUB6Joint.PilotBox.FactoredExactCubic2346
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

def mixedTerm (a : Grid 4) (b : Grid 16) : Term 64 :=
  ⟨signed 2 (mixedProducts a b),sample 2,du*dq⟩
def pureTerm (a : Grid 4) : Term 64 := ⟨signed 3 (pureProducts a),sample 3,du*(du*du)⟩
def tensors (a : Grid 4) (b : Grid 16) : Fin 4 → Term 64 :=
  ![mixedTerm a b,(mixedTerm a b).reindex (cubePerm 4 swap),
    (mixedTerm a b).reindex (cubePerm 4 cycle),pureTerm a]
abbrev terms := tensors u q
abbrev common : ℤ := 20498175976387438519180516075644254844475057495263107659565317577712684976934466609141129126060852717889327149073979578405117662215345902958045047292816902814957568
def factors : Fin 4 → ℤ := ![882717431538751982414407887638578089764393734377754853376,882717431538751982414407887638578089764393734377754853376,882717431538751982414407887638578089764393734377754853376,1]

theorem domain : ∀ t, 0 < (terms t).den := by decide +kernel
theorem denominators : ∀ t, ProjectedTensorBox.scale (terms t).den * factors t = common := by
  decide +kernel

open ProjectionChannels (rowMid rowWidth)
open CubicChannelData2346 (entry midpointData widthData)

/-- The same corrected phase coefficients and quadratic grid in packed form. -/
theorem packed_terms :
    terms = tensors MixedChannelCheck2346.packed PackedQuadratic2346.packed := by
  change tensors MixedChannelCheck2346.tangentGrid QuadraticPhysical2346.grid = _
  rw [MixedChannelCheck2346.grid_eq, PackedQuadratic2346.grid_eq]

/-- Equality to the packed arithmetic for a true physical Gram channel. -/
def channelMatch (p : Fin 30) (j : Fin 64) : Prop :=
  (∑ t, rowMid src (terms t).products (terms t).sample p j * factors t) = entry midpointData p.val j.val ∧
  (∑ t, rowWidth src (terms t).products (terms t).sample p j * factors t) = entry widthData p.val j.val

/-- Check the separately weighted channel values against the original cubic interval. -/
def projectedMatch (i : Fin 21) (j : Fin 64) : Prop :=
  (∑ p, B i p * entry midpointData p.val j.val)*ProjectedCubic2346.scale =
    ProjectedCubic2346.midpoint i j * common ∧
  (∑ p, absInt (B i p) * entry widthData p.val j.val)*ProjectedCubic2346.scale =
    ProjectedCubic2346.width i j * common

end MUB6Joint.PilotBox.FactoredExactCubic2346
