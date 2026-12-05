import MUB6Joint.PilotBox.ShardedQuarticBinding2346.ChannelRows
import MUB6Joint.PilotBox.ShardedQuarticBinding2346.ProjectionRows
import MUB6Joint.PilotBox.FrobeniusSplitOperatorQuartic2346
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.ShardedQuarticBinding2346
open Matrix TangentArithmetic TensorColumns TensorEnclosures
open QatlibOpenQuestions.MUB6.SeedAtlas
open GramVariation (delta)
open DirectDifference (centerProducts normalLift)
open ProjectedPredictor (projected Normal)
open PhysicalNormalMap (Parameters)
open FirstOrderGram (horizontalDirection)
open QuadraticRayJacobian (normalWeight)
open NormalBasis (normalColumn)
private theorem matches (i : Fin 21) (j : Fin 256) :
    (∑ t, ProjectedTensorBox.midpoint src inv (terms t).products (terms t).sample i j * factors t) *
      FrobeniusSplitOperatorQuartic2346.scale = FrobeniusSplitOperatorQuartic2346.midpoint i j * common ∧
    (∑ t, ProjectedTensorBox.width src inv (terms t).products (terms t).sample i j * factors t) *
      FrobeniusSplitOperatorQuartic2346.scale = FrobeniusSplitOperatorQuartic2346.width i j * common := by
  rw [FactoredTensorEnclosures.sum_midpoint, FactoredTensorEnclosures.sum_width]
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order 16 16).surjective j
  have center_eq (p : Fin 30) := (channel_at (allChannelBlocks a p) b).1
  have radius_eq (p : Fin 30) := (channel_at (allChannelBlocks a p) b).2
  simp only [center_eq, radius_eq]
  exact projection_at (allProjectionBlocks a i) b

/-- The finite enclosure binds every entry of the physical fourth-order matrix. -/
theorem interval (H : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box src (1/2^26) i k).Mem (H i k)) (i : Fin 21) (j : Fin 256) :
    |combined H inv terms i j - (FrobeniusSplitOperatorQuartic2346.midpoint i j : ℝ) / (FrobeniusSplitOperatorQuartic2346.scale : ℝ)| ≤
      (FrobeniusSplitOperatorQuartic2346.width i j:ℝ)/(FrobeniusSplitOperatorQuartic2346.widthScale:ℝ) :=
  TensorEnclosures.checked_entry H src inv inside TangentArithmetic.Seed2346.scaled_weights
    terms domain common FrobeniusSplitOperatorQuartic2346.scale (by decide +kernel) (by decide +kernel)
    factors denominators i j (FrobeniusSplitOperatorQuartic2346.midpoint i j) (FrobeniusSplitOperatorQuartic2346.width i j)
    (matches i j).1 (matches i j).2

/-- Fourth residual derivative of the actual quadratic predictor at seed 2346. -/
theorem jet_bound (H : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box src (1/2^26) i k).Mem (H i k)) (p : Parameters) :
    ‖projected (TangentDefect.leftMatrix inv) (centerProducts H)
        (delta (horizontalDirection u du p))
        (delta (horizontalDirection q dq (MixedTensor.dyad p p))) 4 0‖ ≤ (10069105/32768 : ℝ)*‖p‖^4 := by
  rw [QuarticPredictor.action H inv u q du dq (by decide +kernel) (by decide +kernel)]
  have bound := FrobeniusSplitOperatorQuartic2346.operator_bound _ (interval H inside) (fourth p)
  simpa only [fourth_norm] using bound

#print axioms interval
#print axioms jet_bound
run_cmd do
  for decl in [``interval,``jet_bound] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.ShardedQuarticBinding2346
