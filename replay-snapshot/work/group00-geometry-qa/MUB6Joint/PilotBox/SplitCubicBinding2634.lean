import MUB6Joint.PilotBox.FactoredTensorEnclosures
import MUB6Joint.PilotBox.CubicChannelData2634
import MUB6Joint.PilotBox.MixedChannelCheck2634
import MUB6Joint.PilotBox.PackedQuadratic2634
import MUB6Joint.PilotBox.CubicPredictor
import MUB6Joint.PilotBox.TensorEnclosures
import MUB6Joint.PilotBox.QuadraticPhysical2634
import MUB6Joint.PilotBox.FrobeniusSplitOperatorCubic2634
import MUB6Joint.PilotBox.TangentArithmetic2634
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.SplitCubicBinding2634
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

private abbrev src := MUB6Joint.PilotBox.Seed2634.tables
private abbrev B := TangentArithmetic.Seed2634.inverse
private abbrev frame := Group00.seed2634.frame
private abbrev u := TangentArithmetic.corrected frame Group00FrameData.frame2634
private abbrev q := QuadraticPhysical2634.grid
private abbrev du := correctedScale frame
private abbrev dq := QuadraticPhysical2634.den

private def mixedTerm (a : Grid 4) (b : Grid 16) : Term 64 :=
  ⟨signed 2 (mixedProducts a b),sample 2,du*dq⟩
private def pureTerm (a : Grid 4) : Term 64 := ⟨signed 3 (pureProducts a),sample 3,du*(du*du)⟩
private def tensors (a : Grid 4) (b : Grid 16) : Fin 4 → Term 64 :=
  ![mixedTerm a b,(mixedTerm a b).reindex (cubePerm 4 swap),
    (mixedTerm a b).reindex (cubePerm 4 cycle),pureTerm a]
private abbrev terms := tensors u q
private abbrev common : ℤ := 20498175976387438519180516075644254844475057495263107659565317577712684976934466609141129126060852717889327149073979578405117662215345902958045047292816902814957568
private def factors : Fin 4 → ℤ := ![882717431538751982414407887638578089764393734377754853376,882717431538751982414407887638578089764393734377754853376,882717431538751982414407887638578089764393734377754853376,1]

private theorem domain : ∀ t, 0 < (terms t).den := by decide +kernel
private theorem denominators : ∀ t, ProjectedTensorBox.scale (terms t).den * factors t = common := by
  decide +kernel

open ProjectionChannels (rowMid rowWidth)
open CubicChannelData2634 (entry midpointData widthData)

private theorem packed_terms :
    terms = tensors MixedChannelCheck2634.packed PackedQuadratic2634.packed := by
  change tensors MixedChannelCheck2634.tangentGrid QuadraticPhysical2634.grid = _
  rw [MixedChannelCheck2634.grid_eq, PackedQuadratic2634.grid_eq]

private def channelMatch (p : Fin 30) (j : Fin 64) : Prop :=
  (∑ t, rowMid src (terms t).products (terms t).sample p j * factors t) = entry midpointData p.val j.val ∧
  (∑ t, rowWidth src (terms t).products (terms t).sample p j * factors t) = entry widthData p.val j.val

private theorem channels (p : Fin 30) (j : Fin 64) : channelMatch p j := by
  unfold channelMatch
  rw [packed_terms]
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order 4 16).surjective j
  revert b
  fin_cases p <;> fin_cases a <;> decide +kernel

private def projectedMatch (i : Fin 21) (j : Fin 64) : Prop :=
  (∑ p, B i p * entry midpointData p.val j.val)*FrobeniusSplitOperatorCubic2634.scale =
    FrobeniusSplitOperatorCubic2634.midpoint i j * common ∧
  (∑ p, absInt (B i p) * entry widthData p.val j.val)*FrobeniusSplitOperatorCubic2634.scale =
    FrobeniusSplitOperatorCubic2634.width i j * common

private theorem projected_check (i : Fin 21) (j : Fin 64) : projectedMatch i j := by
  unfold projectedMatch
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order 4 16).surjective j
  revert b
  fin_cases i <;> fin_cases a <;> decide +kernel

private theorem matches (i : Fin 21) (j : Fin 64) :
    (∑ t, ProjectedTensorBox.midpoint src B (terms t).products (terms t).sample i j * factors t) *
      FrobeniusSplitOperatorCubic2634.scale = FrobeniusSplitOperatorCubic2634.midpoint i j * common ∧
    (∑ t, ProjectedTensorBox.width src B (terms t).products (terms t).sample i j * factors t) *
      FrobeniusSplitOperatorCubic2634.scale = FrobeniusSplitOperatorCubic2634.width i j * common := by
  rw [FactoredTensorEnclosures.sum_midpoint, FactoredTensorEnclosures.sum_width]
  have center_eq (p : Fin 30) := (channels p j).1
  have radius_eq (p : Fin 30) := (channels p j).2
  simp only [center_eq, radius_eq]
  exact projected_check i j

/-- The exact physical cubic matrix, used by the projected ray operation, lies in its verified box. -/
theorem interval (H : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box src (1/2^26) i k).Mem (H i k)) (i : Fin 21) (j : Fin 64) :
    |combined H B u q du dq i j - (FrobeniusSplitOperatorCubic2634.midpoint i j : ℝ) / (FrobeniusSplitOperatorCubic2634.scale : ℝ)| ≤
      (FrobeniusSplitOperatorCubic2634.width i j:ℝ)/(FrobeniusSplitOperatorCubic2634.widthScale:ℝ) := by
  have enclosure := TensorEnclosures.checked_entry H src B inside TangentArithmetic.Seed2634.scaled_weights
    terms domain common FrobeniusSplitOperatorCubic2634.scale (by decide +kernel) (by decide +kernel)
    factors denominators i j (FrobeniusSplitOperatorCubic2634.midpoint i j) (FrobeniusSplitOperatorCubic2634.width i j)
    (matches i j).1 (matches i j).2
  have actual : TensorEnclosures.combined H B terms = CubicPredictor.combined H B u q du dq := by
    simp [TensorEnclosures.combined,Fin.sum_univ_succ,terms,tensors,Term.physical_reindex,combined,mixedTerm,pureTerm,
      mixedMatrix,pureMatrix, add_assoc]
  rw [actual] at enclosure
  exact enclosure

/-- Apply the certified box to the physical third derivative along the original quadratic chart. -/
theorem jet_bound (H : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box src (1/2^26) i k).Mem (H i k)) (p : Parameters) :
    ‖projected (TangentDefect.leftMatrix B) (centerProducts H)
      (delta (horizontalDirection u du p))
      (delta (horizontalDirection q dq (MixedTensor.dyad p p))) 3 0‖ ≤
    (27836545/65536 : ℝ) * ‖p‖^3 := by
  rw [CubicPredictor.action H B u q du dq (by decide +kernel) (by decide +kernel)]
  simpa only [cube_norm] using FrobeniusSplitOperatorCubic2634.operator_bound _ (interval H inside) (cube p)

#print axioms interval
#print axioms jet_bound
run_cmd do
  for ax in ← Lean.collectAxioms ``jet_bound do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.SplitCubicBinding2634
