import MUB6Joint.PilotBox.ShardedJacobianBinding2346.ChannelRows
import MUB6Joint.PilotBox.ShardedJacobianBinding2346.ProjectionRows
import MUB6Joint.PilotBox.FrobeniusSplitOperatorQJac2346
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedJacobianBinding2346
open Matrix TangentArithmetic TensorColumns TensorEnclosures
open QatlibOpenQuestions.MUB6.SeedAtlas
open GramVariation (delta)
open DirectDifference (centerProducts normalLift)
open ProjectedPredictor (projected Normal)
open PhysicalNormalMap (Parameters)
open FirstOrderGram (horizontalDirection)
open QuadraticRayJacobian (normalWeight)
open NormalBasis (normalColumn)
private theorem matches (i : Fin 21) (j : Fin 336) :
    (∑ t, ProjectedTensorBox.midpoint src inv (terms t).products (terms t).sample i j * factors t) *
      FrobeniusSplitOperatorQJac2346.scale = FrobeniusSplitOperatorQJac2346.midpoint i j * common ∧
    (∑ t, ProjectedTensorBox.width src inv (terms t).products (terms t).sample i j * factors t) *
      FrobeniusSplitOperatorQJac2346.scale = FrobeniusSplitOperatorQJac2346.width i j * common := by
  rw [FactoredTensorEnclosures.sum_midpoint, FactoredTensorEnclosures.sum_width]
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order 16 21).surjective j
  have center_eq (p : Fin 30) := (channel_at (allChannelBlocks a p) b).1
  have radius_eq (p : Fin 30) := (channel_at (allChannelBlocks a p) b).2
  simp only [center_eq, radius_eq]
  exact projection_at (allProjectionBlocks a i) b

/-- The interval entries enclose the second derivative matrix of the genuine normal action. -/
theorem interval (H : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box src (1/2^26) i k).Mem (H i k)) (i : Fin 21) (j : Fin 336) :
    |combined H inv terms i j - (FrobeniusSplitOperatorQJac2346.midpoint i j : ℝ) / (FrobeniusSplitOperatorQJac2346.scale : ℝ)| ≤
      (FrobeniusSplitOperatorQJac2346.width i j:ℝ)/(FrobeniusSplitOperatorQJac2346.widthScale:ℝ) :=
  TensorEnclosures.checked_entry H src inv inside TangentArithmetic.Seed2346.scaled_weights
    terms domain common FrobeniusSplitOperatorQJac2346.scale (by decide +kernel) (by decide +kernel)
    factors denominators i j (FrobeniusSplitOperatorQJac2346.midpoint i j) (FrobeniusSplitOperatorQJac2346.width i j)
    (matches i j).1 (matches i j).2

/-- The second predictor derivative of the normal action meets the seed-specific spectral cap. -/
theorem jet_bound (H : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box src (1/2^26) i k).Mem (H i k)) (p : Parameters) (v : Normal) :
    ‖projected (TangentDefect.leftMatrix inv) (normalWeight (centerProducts H) (normalLift normalColumn v))
        (delta (horizontalDirection u du p))
        (delta (horizontalDirection q dq (MixedTensor.dyad p p))) 2 0‖ ≤
      (1681855/8192 : ℝ)*‖p‖^2*‖v‖ := by
  rw [QuadraticJacobian.second_action H inv u q du dq (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  have bound := FrobeniusSplitOperatorQJac2346.operator_bound _ (interval H inside) (MixedTensor.dyad (MixedTensor.dyad p p) v)
  simpa only [MixedTensor.dyad_norm, pow_two, mul_assoc] using bound

#print axioms interval
#print axioms jet_bound
run_cmd do
  for decl in [``interval,``jet_bound] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.ShardedJacobianBinding2346
