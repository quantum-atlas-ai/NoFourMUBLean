import MUB6Joint.PilotBox.SplitCubicBinding2346
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.SplitCubicBinding2346.IndependentAudit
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

open MUB6Joint.PilotBox.SplitCubicBinding2346

/-- The exact physical cubic matrix, used by the projected ray operation, lies in its verified box. -/
theorem audited_interval (H : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box src (1/2^26) i k).Mem (H i k)) (i : Fin 21) (j : Fin 64) :
    |combined H B u q du dq i j - (FrobeniusSplitOperatorCubic2346.midpoint i j : ℝ) / (FrobeniusSplitOperatorCubic2346.scale : ℝ)| ≤
      (FrobeniusSplitOperatorCubic2346.width i j:ℝ)/(FrobeniusSplitOperatorCubic2346.widthScale:ℝ) :=
  interval H inside i j

/-- Apply the certified box to the physical third derivative along the original quadratic chart. -/
theorem audited_jet_bound (H : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box src (1/2^26) i k).Mem (H i k)) (p : Parameters) :
    ‖projected (TangentDefect.leftMatrix B) (centerProducts H)
      (delta (horizontalDirection u du p))
      (delta (horizontalDirection q dq (MixedTensor.dyad p p))) 3 0‖ ≤
    (6490425/16384 : ℝ) * ‖p‖^3 :=
  jet_bound H inside p

#print axioms audited_interval
#print axioms audited_jet_bound
run_cmd do
  for decl in [``audited_interval,``audited_jet_bound] do
    for a in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected axiom {a}"
end MUB6Joint.PilotBox.SplitCubicBinding2346.IndependentAudit
