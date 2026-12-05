import MUB6Joint.PilotBox.FactoredTensorEnclosures
import MUB6Joint.PilotBox.QuarticChannelData2569
import MUB6Joint.PilotBox.MixedChannelCheck2569
import MUB6Joint.PilotBox.PackedQuadratic2569
import MUB6Joint.PilotBox.QuarticPredictor
import MUB6Joint.PilotBox.QuadraticPhysical2569
import MUB6Joint.PilotBox.FrobeniusSplitOperatorQuartic2569
import MUB6Joint.PilotBox.TangentArithmetic2569
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.SplitQuarticBinding2569
open Matrix TangentArithmetic TensorColumns TensorEnclosures
open QatlibOpenQuestions.MUB6.SeedAtlas QatlibOpenQuestions.MUB6.FourierSeedReuse
open GramVariation (delta)
open DirectDifference (centerProducts)
open ProjectedPredictor (projected)
open PhysicalNormalMap (Parameters)
open FirstOrderGram (horizontalDirection)

private abbrev src := MUB6Joint.PilotBox.Seed2569.tables
private abbrev inv := TangentArithmetic.Seed2569.inverse
private abbrev frame := Group00.seed2569.frame
private abbrev u := TangentArithmetic.corrected frame Group00FrameData.frame2569
private abbrev q := QuadraticPhysical2569.grid
private abbrev du := correctedScale frame
private abbrev dq := QuadraticPhysical2569.den
private abbrev terms := QuarticPredictor.terms u q du dq
private abbrev common : ℤ := 2057060697678260718644150174950154076497303214450052004585756123365995387097784714334473976166084875375046447435938434983201056420413013526557778877630650416407359987871272862478226775853576740504321755447296
private def factors : Fin 10 → ℤ := ![779190063942371293016260314480379081594594453346606733423782169371070181516424330938612198888105021217123258597376, 779190063942371293016260314480379081594594453346606733423782169371070181516424330938612198888105021217123258597376, 779190063942371293016260314480379081594594453346606733423782169371070181516424330938612198888105021217123258597376, 882717431538751982414407887638578089764393734377754853376, 882717431538751982414407887638578089764393734377754853376, 882717431538751982414407887638578089764393734377754853376, 882717431538751982414407887638578089764393734377754853376, 882717431538751982414407887638578089764393734377754853376, 882717431538751982414407887638578089764393734377754853376, 1]

private theorem domain : ∀ t, 0 < (terms t).den := by decide +kernel
private theorem denominators : ∀ t, ProjectedTensorBox.scale (terms t).den * factors t = common := by
  decide +kernel

open ProjectionChannels (rowMid rowWidth)
open QuarticChannelData2569 (entry midpointData widthData)

private theorem packed_terms :
    terms = QuarticPredictor.terms MixedChannelCheck2569.packed PackedQuadratic2569.packed du dq := by
  change QuarticPredictor.terms MixedChannelCheck2569.tangentGrid q du dq = _
  rw [MixedChannelCheck2569.grid_eq, PackedQuadratic2569.grid_eq]

private def channelMatch (p : Fin 30) (j : Fin 256) : Prop :=
  (∑ t, rowMid src (terms t).products (terms t).sample p j * factors t) = entry midpointData p.val j.val ∧
  (∑ t, rowWidth src (terms t).products (terms t).sample p j * factors t) = entry widthData p.val j.val

private instance (p : Fin 30) (j : Fin 256) : Decidable (channelMatch p j) := by
  unfold channelMatch
  infer_instance

private theorem channels (p : Fin 30) (j : Fin 256) : channelMatch p j := by
  unfold channelMatch
  rw [packed_terms]
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order 16 16).surjective j
  revert b
  fin_cases p <;> fin_cases a <;> decide +kernel

private def projectedMatch (i : Fin 21) (j : Fin 256) : Prop :=
  (∑ p, inv i p * entry midpointData p.val j.val)*FrobeniusSplitOperatorQuartic2569.scale =
    FrobeniusSplitOperatorQuartic2569.midpoint i j * common ∧
  (∑ p, absInt (inv i p) * entry widthData p.val j.val)*FrobeniusSplitOperatorQuartic2569.scale =
    FrobeniusSplitOperatorQuartic2569.width i j * common

private instance (i : Fin 21) (j : Fin 256) : Decidable (projectedMatch i j) := by
  unfold projectedMatch
  infer_instance

private theorem projected_check (i : Fin 21) (j : Fin 256) : projectedMatch i j := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order 8 32).surjective j
  revert b
  fin_cases i <;> fin_cases a <;> decide +kernel

private theorem matches (i : Fin 21) (j : Fin 256) :
    (∑ t, ProjectedTensorBox.midpoint src inv (terms t).products (terms t).sample i j * factors t) *
      FrobeniusSplitOperatorQuartic2569.scale = FrobeniusSplitOperatorQuartic2569.midpoint i j * common ∧
    (∑ t, ProjectedTensorBox.width src inv (terms t).products (terms t).sample i j * factors t) *
      FrobeniusSplitOperatorQuartic2569.scale = FrobeniusSplitOperatorQuartic2569.width i j * common := by
  rw [FactoredTensorEnclosures.sum_midpoint, FactoredTensorEnclosures.sum_width]
  have center_eq (p : Fin 30) := (channels p j).1
  have radius_eq (p : Fin 30) := (channels p j).2
  simp only [center_eq, radius_eq]
  exact projected_check i j

/-- The finite enclosure binds every entry of the physical fourth-order matrix. -/
theorem interval (H : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box src (1/2^26) i k).Mem (H i k)) (i : Fin 21) (j : Fin 256) :
    |combined H inv terms i j - (FrobeniusSplitOperatorQuartic2569.midpoint i j : ℝ) / (FrobeniusSplitOperatorQuartic2569.scale : ℝ)| ≤
      (FrobeniusSplitOperatorQuartic2569.width i j:ℝ)/(FrobeniusSplitOperatorQuartic2569.widthScale:ℝ) :=
  TensorEnclosures.checked_entry H src inv inside TangentArithmetic.Seed2569.scaled_weights
    terms domain common FrobeniusSplitOperatorQuartic2569.scale (by decide +kernel) (by decide +kernel)
    factors denominators i j (FrobeniusSplitOperatorQuartic2569.midpoint i j) (FrobeniusSplitOperatorQuartic2569.width i j)
    (matches i j).1 (matches i j).2

/-- Fourth residual derivative of the actual quadratic predictor at seed 2569. -/
theorem jet_bound (H : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box src (1/2^26) i k).Mem (H i k)) (p : Parameters) :
    ‖projected (TangentDefect.leftMatrix inv) (centerProducts H)
        (delta (horizontalDirection u du p))
        (delta (horizontalDirection q dq (MixedTensor.dyad p p))) 4 0‖ ≤ (15397607/65536 : ℝ)*‖p‖^4 := by
  rw [QuarticPredictor.action H inv u q du dq (by decide +kernel) (by decide +kernel)]
  have bound := FrobeniusSplitOperatorQuartic2569.operator_bound _ (interval H inside) (fourth p)
  simpa only [fourth_norm] using bound

#print axioms interval
#print axioms jet_bound
run_cmd do
  for decl in [``interval,``jet_bound] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.SplitQuarticBinding2569
