import MUB6Joint.PilotBox.SplitJacobianBinding2346.Data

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

open ProjectionChannels (rowMid rowWidth)
open QJacChannelData2346 (entry midpointData widthData)

private theorem matched_entries (hc : ∀ p j, channelMatch p j) (hp : ∀ i j, projectedMatch i j) (i : Fin 21) (j : Fin 336) :
    (∑ t, ProjectedTensorBox.midpoint src inv (terms t).products (terms t).sample i j * factors t) *
      FrobeniusSplitOperatorQJac2346.scale = FrobeniusSplitOperatorQJac2346.midpoint i j * common ∧
    (∑ t, ProjectedTensorBox.width src inv (terms t).products (terms t).sample i j * factors t) *
      FrobeniusSplitOperatorQJac2346.scale = FrobeniusSplitOperatorQJac2346.width i j * common := by
  rw [FactoredTensorEnclosures.sum_midpoint, FactoredTensorEnclosures.sum_width]
  have center_eq (p : Fin 30) := (hc p j).1
  have radius_eq (p : Fin 30) := (hc p j).2
  simp only [center_eq, radius_eq]
  exact hp i j

/-- The interval entries enclose the second derivative matrix of the genuine normal action. -/
theorem interval_of_checks (hc : ∀ p j, channelMatch p j) (hp : ∀ i j, projectedMatch i j) (H : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box src (1/2^26) i k).Mem (H i k)) (i : Fin 21) (j : Fin 336) :
    |combined H inv terms i j - (FrobeniusSplitOperatorQJac2346.midpoint i j : ℝ) / (FrobeniusSplitOperatorQJac2346.scale : ℝ)| ≤
      (FrobeniusSplitOperatorQJac2346.width i j:ℝ)/(FrobeniusSplitOperatorQJac2346.widthScale:ℝ) :=
  TensorEnclosures.checked_entry H src inv inside TangentArithmetic.Seed2346.scaled_weights
    terms domain common FrobeniusSplitOperatorQJac2346.scale (by decide +kernel) (by decide +kernel)
    factors denominators i j (FrobeniusSplitOperatorQJac2346.midpoint i j) (FrobeniusSplitOperatorQJac2346.width i j)
    (matched_entries hc hp i j).1 (matched_entries hc hp i j).2

/-- The second predictor derivative of the normal action meets the seed-specific spectral cap. -/
theorem jet_bound_of_checks (hc : ∀ p j, channelMatch p j) (hp : ∀ i j, projectedMatch i j) (H : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box src (1/2^26) i k).Mem (H i k)) (p : Parameters) (v : Normal) :
    ‖projected (TangentDefect.leftMatrix inv) (normalWeight (centerProducts H) (normalLift normalColumn v))
        (delta (horizontalDirection u du p))
        (delta (horizontalDirection q dq (MixedTensor.dyad p p))) 2 0‖ ≤
      (1681855/8192 : ℝ)*‖p‖^2*‖v‖ := by
  rw [QuadraticJacobian.second_action H inv u q du dq (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  have bound := FrobeniusSplitOperatorQJac2346.operator_bound _ (interval_of_checks hc hp H inside) (MixedTensor.dyad (MixedTensor.dyad p p) v)
  have e1 : ‖(MixedTensor.dyad p p : EuclideanSpace ℝ (Fin 16))‖ = ‖p‖*‖p‖ :=
    MixedTensor.dyad_norm (m:=4) (n:=4) p p
  have e2 : ‖(MixedTensor.dyad (MixedTensor.dyad p p) v : EuclideanSpace ℝ (Fin 336))‖ =
      ‖(MixedTensor.dyad p p : EuclideanSpace ℝ (Fin 16))‖*‖v‖ :=
    MixedTensor.dyad_norm (m:=16) (n:=21) (MixedTensor.dyad p p) v
  have en : (1681855/8192:ℝ)*‖(MixedTensor.dyad (MixedTensor.dyad p p) v : EuclideanSpace ℝ (Fin 336))‖ =
      (1681855/8192:ℝ)*‖p‖^2*‖v‖ := by
    rw [e2,e1,pow_two]
    ring
  exact bound.trans_eq en

#print axioms interval_of_checks
#print axioms jet_bound_of_checks
run_cmd do
  for decl in [``interval_of_checks,``jet_bound_of_checks] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.SplitJacobianBinding2346
