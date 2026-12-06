import MUB6Joint.PilotBox.FactoredTensorEnclosures
import MUB6Joint.PilotBox.QJacChannelData2346
import MUB6Joint.PilotBox.MixedChannelCheck2346
import MUB6Joint.PilotBox.PackedQuadratic2346
import MUB6Joint.PilotBox.QuadraticJacobian
import MUB6Joint.PilotBox.QuadraticPhysical2346
import MUB6Joint.PilotBox.FrobeniusSplitOperatorQJac2346
import MUB6Joint.PilotBox.TangentArithmetic2346
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.SplitJacobianBinding2346
open Matrix TangentArithmetic TensorEnclosures
open QatlibOpenQuestions.MUB6.SeedAtlas QatlibOpenQuestions.MUB6.FourierSeedReuse
open GramVariation (delta)
open DirectDifference (centerProducts normalLift)
open ProjectedPredictor (Normal projected)
open PhysicalNormalMap (Parameters)
open FirstOrderGram (horizontalDirection)
open NormalBasis (xscale normalColumn)
open QuadraticRayJacobian (normalWeight)

abbrev src := MUB6Joint.PilotBox.Seed2346.tables
abbrev inv := TangentArithmetic.Seed2346.inverse
abbrev frame := Group00.seed2346.frame
abbrev u := TangentArithmetic.corrected frame Group00FrameData.frame2346
abbrev q := QuadraticPhysical2346.grid
abbrev du := correctedScale frame
abbrev dq := QuadraticPhysical2346.den
abbrev terms := QuadraticJacobian.secondTerms u q du dq
abbrev common : ℤ := 2119461720045989692841828223801421222175218207764219463780825420810744164138668344419173103881334557175183513003872174854186898349040336896
def factors : Fin 2 → ℤ := ![882717431538751982414407887638578089764393734377754853376,1]

theorem domain : ∀ t, 0 < (terms t).den := by decide +kernel
theorem denominators : ∀ t, ProjectedTensorBox.scale (terms t).den * factors t = common := by
  decide +kernel

open ProjectionChannels (rowMid rowWidth)
open QJacChannelData2346 (entry midpointData widthData)

theorem packed_terms :
    terms = QuadraticJacobian.secondTerms MixedChannelCheck2346.packed PackedQuadratic2346.packed du dq := by
  change QuadraticJacobian.secondTerms MixedChannelCheck2346.tangentGrid QuadraticPhysical2346.grid du dq = _
  rw [MixedChannelCheck2346.grid_eq, PackedQuadratic2346.grid_eq]

def channelMatch (p : Fin 30) (j : Fin 336) : Prop :=
  (∑ t, rowMid src (terms t).products (terms t).sample p j * factors t) = entry midpointData p.val j.val ∧
  (∑ t, rowWidth src (terms t).products (terms t).sample p j * factors t) = entry widthData p.val j.val

def projectedMatch (i : Fin 21) (j : Fin 336) : Prop :=
  (∑ p, inv i p * entry midpointData p.val j.val)*FrobeniusSplitOperatorQJac2346.scale =
    FrobeniusSplitOperatorQJac2346.midpoint i j * common ∧
  (∑ p, absInt (inv i p) * entry widthData p.val j.val)*FrobeniusSplitOperatorQJac2346.scale =
    FrobeniusSplitOperatorQJac2346.width i j * common

instance (p : Fin 30) (j : Fin 336) : Decidable (channelMatch p j) := by
  unfold channelMatch
  infer_instance
instance (i : Fin 21) (j : Fin 336) : Decidable (projectedMatch i j) := by
  unfold projectedMatch
  infer_instance

end MUB6Joint.PilotBox.SplitJacobianBinding2346
