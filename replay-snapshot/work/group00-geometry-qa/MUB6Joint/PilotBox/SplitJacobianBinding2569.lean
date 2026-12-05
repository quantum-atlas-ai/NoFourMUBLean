import MUB6Joint.PilotBox.FactoredTensorEnclosures
import MUB6Joint.PilotBox.QJacChannelData2569
import MUB6Joint.PilotBox.MixedChannelCheck2569
import MUB6Joint.PilotBox.PackedQuadratic2569
import MUB6Joint.PilotBox.QuadraticJacobian
import MUB6Joint.PilotBox.QuadraticPhysical2569
import MUB6Joint.PilotBox.FrobeniusSplitOperatorQJac2569
import MUB6Joint.PilotBox.TangentArithmetic2569
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.SplitJacobianBinding2569
open Matrix TangentArithmetic TensorEnclosures
open QatlibOpenQuestions.MUB6.SeedAtlas QatlibOpenQuestions.MUB6.FourierSeedReuse
open GramVariation (delta)
open DirectDifference (centerProducts normalLift)
open ProjectedPredictor (Normal projected)
open PhysicalNormalMap (Parameters)
open FirstOrderGram (horizontalDirection)
open NormalBasis (xscale normalColumn)
open QuadraticRayJacobian (normalWeight)

private abbrev src := MUB6Joint.PilotBox.Seed2569.tables
private abbrev inv := TangentArithmetic.Seed2569.inverse
private abbrev frame := Group00.seed2569.frame
private abbrev u := TangentArithmetic.corrected frame Group00FrameData.frame2569
private abbrev q := QuadraticPhysical2569.grid
private abbrev du := correctedScale frame
private abbrev dq := QuadraticPhysical2569.den
private abbrev terms := QuadraticJacobian.secondTerms u q du dq
private abbrev common : ℤ := 2119461720045989692841828223801421222175218207764219463780825420810744164138668344419173103881334557175183513003872174854186898349040336896
private def factors : Fin 2 → ℤ := ![882717431538751982414407887638578089764393734377754853376,1]

private theorem domain : ∀ t, 0 < (terms t).den := by decide +kernel
private theorem denominators : ∀ t, ProjectedTensorBox.scale (terms t).den * factors t = common := by
  decide +kernel

open ProjectionChannels (rowMid rowWidth)
open QJacChannelData2569 (entry midpointData widthData)

private theorem packed_terms :
    terms = QuadraticJacobian.secondTerms MixedChannelCheck2569.packed PackedQuadratic2569.packed du dq := by
  change QuadraticJacobian.secondTerms MixedChannelCheck2569.tangentGrid QuadraticPhysical2569.grid du dq = _
  rw [MixedChannelCheck2569.grid_eq, PackedQuadratic2569.grid_eq]

private def channelMatch (p : Fin 30) (j : Fin 336) : Prop :=
  (∑ t, rowMid src (terms t).products (terms t).sample p j * factors t) = entry midpointData p.val j.val ∧
  (∑ t, rowWidth src (terms t).products (terms t).sample p j * factors t) = entry widthData p.val j.val

private theorem channels (p : Fin 30) (j : Fin 336) : channelMatch p j := by
  unfold channelMatch
  rw [packed_terms]
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order 16 21).surjective j
  revert b
  fin_cases p <;> fin_cases a <;> decide +kernel

private def projectedMatch (i : Fin 21) (j : Fin 336) : Prop :=
  (∑ p, inv i p * entry midpointData p.val j.val)*FrobeniusSplitOperatorQJac2569.scale =
    FrobeniusSplitOperatorQJac2569.midpoint i j * common ∧
  (∑ p, absInt (inv i p) * entry widthData p.val j.val)*FrobeniusSplitOperatorQJac2569.scale =
    FrobeniusSplitOperatorQJac2569.width i j * common

private theorem projected_check (i : Fin 21) (j : Fin 336) : projectedMatch i j := by
  unfold projectedMatch
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order 16 21).surjective j
  revert b
  fin_cases i <;> fin_cases a <;> decide +kernel

private theorem matches (i : Fin 21) (j : Fin 336) :
    (∑ t, ProjectedTensorBox.midpoint src inv (terms t).products (terms t).sample i j * factors t) *
      FrobeniusSplitOperatorQJac2569.scale = FrobeniusSplitOperatorQJac2569.midpoint i j * common ∧
    (∑ t, ProjectedTensorBox.width src inv (terms t).products (terms t).sample i j * factors t) *
      FrobeniusSplitOperatorQJac2569.scale = FrobeniusSplitOperatorQJac2569.width i j * common := by
  rw [FactoredTensorEnclosures.sum_midpoint, FactoredTensorEnclosures.sum_width]
  have center_eq (p : Fin 30) := (channels p j).1
  have radius_eq (p : Fin 30) := (channels p j).2
  simp only [center_eq, radius_eq]
  exact projected_check i j

/-- The interval entries enclose the second derivative matrix of the genuine normal action. -/
theorem interval (H : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box src (1/2^26) i k).Mem (H i k)) (i : Fin 21) (j : Fin 336) :
    |combined H inv terms i j - (FrobeniusSplitOperatorQJac2569.midpoint i j : ℝ) / (FrobeniusSplitOperatorQJac2569.scale : ℝ)| ≤
      (FrobeniusSplitOperatorQJac2569.width i j:ℝ)/(FrobeniusSplitOperatorQJac2569.widthScale:ℝ) :=
  TensorEnclosures.checked_entry H src inv inside TangentArithmetic.Seed2569.scaled_weights
    terms domain common FrobeniusSplitOperatorQJac2569.scale (by decide +kernel) (by decide +kernel)
    factors denominators i j (FrobeniusSplitOperatorQJac2569.midpoint i j) (FrobeniusSplitOperatorQJac2569.width i j)
    (matches i j).1 (matches i j).2

/-- The second predictor derivative of the normal action meets the seed-specific spectral cap. -/
theorem jet_bound (H : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box src (1/2^26) i k).Mem (H i k)) (p : Parameters) (v : Normal) :
    ‖projected (TangentDefect.leftMatrix inv) (normalWeight (centerProducts H) (normalLift normalColumn v))
        (delta (horizontalDirection u du p))
        (delta (horizontalDirection q dq (MixedTensor.dyad p p))) 2 0‖ ≤
      (10317379/65536 : ℝ)*‖p‖^2*‖v‖ := by
  rw [QuadraticJacobian.second_action H inv u q du dq (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  have bound := FrobeniusSplitOperatorQJac2569.operator_bound _ (interval H inside) (MixedTensor.dyad (MixedTensor.dyad p p) v)
  simpa only [MixedTensor.dyad_norm, pow_two, mul_assoc] using bound

#print axioms interval
#print axioms jet_bound
run_cmd do
  for decl in [``interval,``jet_bound] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.SplitJacobianBinding2569
