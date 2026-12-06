import MUB6Joint.PilotBox.SplitCubicBinding2346.Data
import MUB6Joint.PilotBox.SplitCubicBinding2346.Proof
import MUB6Joint.PilotBox.SplitCubicBinding2346.ChannelsBatch00
import MUB6Joint.PilotBox.SplitCubicBinding2346.ChannelsBatch05
import MUB6Joint.PilotBox.SplitCubicBinding2346.ChannelsBatch10
import MUB6Joint.PilotBox.SplitCubicBinding2346.ChannelsBatch15
import MUB6Joint.PilotBox.SplitCubicBinding2346.ChannelsBatch20
import MUB6Joint.PilotBox.SplitCubicBinding2346.ChannelsBatch25
import MUB6Joint.PilotBox.SplitCubicBinding2346.ProjectedBatch00
import MUB6Joint.PilotBox.SplitCubicBinding2346.ProjectedBatch05
import MUB6Joint.PilotBox.SplitCubicBinding2346.ProjectedBatch10
import MUB6Joint.PilotBox.SplitCubicBinding2346.ProjectedBatch15
import MUB6Joint.PilotBox.SplitCubicBinding2346.ProjectedBatch20

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.SplitCubicBinding2346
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

open ProjectionChannels (rowMid rowWidth)
open CubicChannelData2346 (entry midpointData widthData)

private theorem channels (p : Fin 30) (j : Fin 64) : channelMatch p j := by
  fin_cases p
  · exact channels_row00 j
  · exact channels_row01 j
  · exact channels_row02 j
  · exact channels_row03 j
  · exact channels_row04 j
  · exact channels_row05 j
  · exact channels_row06 j
  · exact channels_row07 j
  · exact channels_row08 j
  · exact channels_row09 j
  · exact channels_row10 j
  · exact channels_row11 j
  · exact channels_row12 j
  · exact channels_row13 j
  · exact channels_row14 j
  · exact channels_row15 j
  · exact channels_row16 j
  · exact channels_row17 j
  · exact channels_row18 j
  · exact channels_row19 j
  · exact channels_row20 j
  · exact channels_row21 j
  · exact channels_row22 j
  · exact channels_row23 j
  · exact channels_row24 j
  · exact channels_row25 j
  · exact channels_row26 j
  · exact channels_row27 j
  · exact channels_row28 j
  · exact channels_row29 j

private theorem projected_check (i : Fin 21) (j : Fin 64) : projectedMatch i j := by
  fin_cases i
  · exact projected_row00 j
  · exact projected_row01 j
  · exact projected_row02 j
  · exact projected_row03 j
  · exact projected_row04 j
  · exact projected_row05 j
  · exact projected_row06 j
  · exact projected_row07 j
  · exact projected_row08 j
  · exact projected_row09 j
  · exact projected_row10 j
  · exact projected_row11 j
  · exact projected_row12 j
  · exact projected_row13 j
  · exact projected_row14 j
  · exact projected_row15 j
  · exact projected_row16 j
  · exact projected_row17 j
  · exact projected_row18 j
  · exact projected_row19 j
  · exact projected_row20 j

/-- The exact physical cubic matrix, used by the projected ray operation, lies in its verified box. -/
theorem interval (H : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box src (1/2^26) i k).Mem (H i k)) (i : Fin 21) (j : Fin 64) :
    |combined H B u q du dq i j - (FrobeniusSplitOperatorCubic2346.midpoint i j : ℝ) / (FrobeniusSplitOperatorCubic2346.scale : ℝ)| ≤
      (FrobeniusSplitOperatorCubic2346.width i j:ℝ)/(FrobeniusSplitOperatorCubic2346.widthScale:ℝ) :=
  interval_of_checks channels projected_check H inside i j

/-- Apply the certified box to the physical third derivative along the original quadratic chart. -/
theorem jet_bound (H : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box src (1/2^26) i k).Mem (H i k)) (p : Parameters) :
    ‖projected (TangentDefect.leftMatrix B) (centerProducts H)
      (delta (horizontalDirection u du p))
      (delta (horizontalDirection q dq (MixedTensor.dyad p p))) 3 0‖ ≤
    (6490425/16384 : ℝ) * ‖p‖^3 :=
  jet_bound_of_checks channels projected_check H inside p

#print axioms interval
#print axioms jet_bound
run_cmd do
  for ax in ← Lean.collectAxioms ``jet_bound do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.SplitCubicBinding2346
