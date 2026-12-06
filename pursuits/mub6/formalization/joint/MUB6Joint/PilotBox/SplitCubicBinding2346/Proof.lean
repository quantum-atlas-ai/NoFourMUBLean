import MUB6Joint.PilotBox.SplitCubicBinding2346.Data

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

private theorem matched_entries (hc : ∀ p j, channelMatch p j) (hp : ∀ i j, projectedMatch i j) (i : Fin 21) (j : Fin 64) :
    (∑ t, ProjectedTensorBox.midpoint src B (terms t).products (terms t).sample i j * factors t) *
      FrobeniusSplitOperatorCubic2346.scale = FrobeniusSplitOperatorCubic2346.midpoint i j * common ∧
    (∑ t, ProjectedTensorBox.width src B (terms t).products (terms t).sample i j * factors t) *
      FrobeniusSplitOperatorCubic2346.scale = FrobeniusSplitOperatorCubic2346.width i j * common := by
  rw [FactoredTensorEnclosures.sum_midpoint, FactoredTensorEnclosures.sum_width]
  have center_eq (p : Fin 30) := (hc p j).1
  have radius_eq (p : Fin 30) := (hc p j).2
  simp only [center_eq, radius_eq]
  exact hp i j

/-- The exact physical cubic matrix, used by the projected ray operation, lies in its verified box. -/
theorem interval_of_checks (hc : ∀ p j, channelMatch p j) (hp : ∀ i j, projectedMatch i j) (H : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box src (1/2^26) i k).Mem (H i k)) (i : Fin 21) (j : Fin 64) :
    |combined H B u q du dq i j - (FrobeniusSplitOperatorCubic2346.midpoint i j : ℝ) / (FrobeniusSplitOperatorCubic2346.scale : ℝ)| ≤
      (FrobeniusSplitOperatorCubic2346.width i j:ℝ)/(FrobeniusSplitOperatorCubic2346.widthScale:ℝ) := by
  have enclosure := TensorEnclosures.checked_entry H src B inside TangentArithmetic.Seed2346.scaled_weights
    terms domain common FrobeniusSplitOperatorCubic2346.scale (by decide +kernel) (by decide +kernel)
    factors denominators i j (FrobeniusSplitOperatorCubic2346.midpoint i j) (FrobeniusSplitOperatorCubic2346.width i j)
    (matched_entries hc hp i j).1 (matched_entries hc hp i j).2
  have actual : TensorEnclosures.combined H B terms = CubicPredictor.combined H B u q du dq := by
    simp [TensorEnclosures.combined,Fin.sum_univ_succ,terms,tensors,Term.physical_reindex,combined,mixedTerm,pureTerm,
      mixedMatrix,pureMatrix, add_assoc]
  rw [actual] at enclosure
  exact enclosure

/-- Apply the certified box to the physical third derivative along the original quadratic chart. -/
theorem jet_bound_of_checks (hc : ∀ p j, channelMatch p j) (hp : ∀ i j, projectedMatch i j) (H : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box src (1/2^26) i k).Mem (H i k)) (p : Parameters) :
    ‖projected (TangentDefect.leftMatrix B) (centerProducts H)
      (delta (horizontalDirection u du p))
      (delta (horizontalDirection q dq (MixedTensor.dyad p p))) 3 0‖ ≤
    (6490425/16384 : ℝ) * ‖p‖^3 := by
  rw [CubicPredictor.action H B u q du dq (by decide +kernel) (by decide +kernel)]
  have bound := FrobeniusSplitOperatorCubic2346.operator_bound _ (interval_of_checks hc hp H inside) (TensorColumns.cube (n:=4) p)
  have e : ‖(TensorColumns.cube (n:=4) p : EuclideanSpace ℝ (Fin 64))‖ = ‖p‖^3 :=
    TensorColumns.cube_norm (n:=4) p
  exact bound.trans_eq (congrArg (fun z : ℝ => (6490425/16384:ℝ) * z) e)

#print axioms interval_of_checks
#print axioms jet_bound_of_checks
run_cmd do
  for ax in ← Lean.collectAxioms ``jet_bound_of_checks do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.SplitCubicBinding2346
