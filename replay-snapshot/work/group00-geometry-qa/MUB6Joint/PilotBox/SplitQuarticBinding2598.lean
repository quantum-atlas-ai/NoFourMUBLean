import MUB6Joint.PilotBox.FactoredTensorEnclosures
import MUB6Joint.PilotBox.QuarticChannelData2598
import MUB6Joint.PilotBox.MixedChannelCheck2598
import MUB6Joint.PilotBox.PackedQuadratic2598
import MUB6Joint.PilotBox.QuarticPredictor
import MUB6Joint.PilotBox.QuadraticPhysical2598
import MUB6Joint.PilotBox.FrobeniusSplitOperatorQuartic2598
import MUB6Joint.PilotBox.TangentArithmetic2598
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.SplitQuarticBinding2598
open Matrix TangentArithmetic TensorColumns TensorEnclosures
open QatlibOpenQuestions.MUB6.SeedAtlas QatlibOpenQuestions.MUB6.FourierSeedReuse
open GramVariation (delta)
open DirectDifference (centerProducts)
open ProjectedPredictor (projected)
open PhysicalNormalMap (Parameters)
open FirstOrderGram (horizontalDirection)

private abbrev src := MUB6Joint.PilotBox.Seed2598.tables
private abbrev inv := TangentArithmetic.Seed2598.inverse
private abbrev frame := Group00.seed2598.frame
private abbrev u := TangentArithmetic.corrected frame Group00FrameData.frame2598
private abbrev q := QuadraticPhysical2598.grid
private abbrev du := correctedScale frame
private abbrev dq := QuadraticPhysical2598.den
private abbrev terms := QuarticPredictor.terms u q du dq
private abbrev common : ℤ := 128566293604891294915259385934384629781081450903128250286609757710374711693611544645904623510380304710940402964746152186450066026275813345409861179851915651025459999241954553904889173490848546281520109715456
private def factors : Fin 10 → ℤ := ![48699378996398205813516269655023692599662153334162920838986385585691886344776520683663262430506563826070203662336, 48699378996398205813516269655023692599662153334162920838986385585691886344776520683663262430506563826070203662336, 48699378996398205813516269655023692599662153334162920838986385585691886344776520683663262430506563826070203662336, 220679357884687995603601971909644522441098433594438713344, 220679357884687995603601971909644522441098433594438713344, 220679357884687995603601971909644522441098433594438713344, 220679357884687995603601971909644522441098433594438713344, 220679357884687995603601971909644522441098433594438713344, 220679357884687995603601971909644522441098433594438713344, 1]

private theorem domain : ∀ t, 0 < (terms t).den := by decide +kernel
private theorem denominators : ∀ t, ProjectedTensorBox.scale (terms t).den * factors t = common := by
  decide +kernel

open ProjectionChannels (rowMid rowWidth)
open QuarticChannelData2598 (entry midpointData widthData)

private theorem packed_terms :
    terms = QuarticPredictor.terms MixedChannelCheck2598.packed PackedQuadratic2598.packed du dq := by
  change QuarticPredictor.terms MixedChannelCheck2598.tangentGrid q du dq = _
  rw [MixedChannelCheck2598.grid_eq, PackedQuadratic2598.grid_eq]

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
  (∑ p, inv i p * entry midpointData p.val j.val)*FrobeniusSplitOperatorQuartic2598.scale =
    FrobeniusSplitOperatorQuartic2598.midpoint i j * common ∧
  (∑ p, absInt (inv i p) * entry widthData p.val j.val)*FrobeniusSplitOperatorQuartic2598.scale =
    FrobeniusSplitOperatorQuartic2598.width i j * common

private instance (i : Fin 21) (j : Fin 256) : Decidable (projectedMatch i j) := by
  unfold projectedMatch
  infer_instance

private theorem projected_check (i : Fin 21) (j : Fin 256) : projectedMatch i j := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order 8 32).surjective j
  revert b
  fin_cases i <;> fin_cases a <;> decide +kernel

private theorem matches (i : Fin 21) (j : Fin 256) :
    (∑ t, ProjectedTensorBox.midpoint src inv (terms t).products (terms t).sample i j * factors t) *
      FrobeniusSplitOperatorQuartic2598.scale = FrobeniusSplitOperatorQuartic2598.midpoint i j * common ∧
    (∑ t, ProjectedTensorBox.width src inv (terms t).products (terms t).sample i j * factors t) *
      FrobeniusSplitOperatorQuartic2598.scale = FrobeniusSplitOperatorQuartic2598.width i j * common := by
  rw [FactoredTensorEnclosures.sum_midpoint, FactoredTensorEnclosures.sum_width]
  have center_eq (p : Fin 30) := (channels p j).1
  have radius_eq (p : Fin 30) := (channels p j).2
  simp only [center_eq, radius_eq]
  exact projected_check i j

/-- The finite enclosure binds every entry of the physical fourth-order matrix. -/
theorem interval (H : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box src (1/2^26) i k).Mem (H i k)) (i : Fin 21) (j : Fin 256) :
    |combined H inv terms i j - (FrobeniusSplitOperatorQuartic2598.midpoint i j : ℝ) / (FrobeniusSplitOperatorQuartic2598.scale : ℝ)| ≤
      (FrobeniusSplitOperatorQuartic2598.width i j:ℝ)/(FrobeniusSplitOperatorQuartic2598.widthScale:ℝ) :=
  TensorEnclosures.checked_entry H src inv inside TangentArithmetic.Seed2598.scaled_weights
    terms domain common FrobeniusSplitOperatorQuartic2598.scale (by decide +kernel) (by decide +kernel)
    factors denominators i j (FrobeniusSplitOperatorQuartic2598.midpoint i j) (FrobeniusSplitOperatorQuartic2598.width i j)
    (matches i j).1 (matches i j).2

/-- Fourth residual derivative of the actual quadratic predictor at seed 2598. -/
theorem jet_bound (H : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box src (1/2^26) i k).Mem (H i k)) (p : Parameters) :
    ‖projected (TangentDefect.leftMatrix inv) (centerProducts H)
        (delta (horizontalDirection u du p))
        (delta (horizontalDirection q dq (MixedTensor.dyad p p))) 4 0‖ ≤ (196793/1024 : ℝ)*‖p‖^4 := by
  rw [QuarticPredictor.action H inv u q du dq (by decide +kernel) (by decide +kernel)]
  have bound := FrobeniusSplitOperatorQuartic2598.operator_bound _ (interval H inside) (fourth p)
  simpa only [fourth_norm] using bound

#print axioms interval
#print axioms jet_bound
run_cmd do
  for decl in [``interval,``jet_bound] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.SplitQuarticBinding2598
