import MUB6Joint.PilotBox.SplitMixedProjectionLiteral2598
import MUB6Joint.PilotBox.FrobeniusSplitOperatorMixed2598
import MUB6Joint.PilotBox.MixedChannelCheck2598
import MUB6Joint.PilotBox.MixedCoefficient
import MUB6Joint.PilotBox.TangentArithmetic2598
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.SplitMixedBinding2598
open Matrix TangentArithmetic
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open QatlibOpenQuestions.MUB6.SeedAtlas.NormalBasis (expanded xscale)

private abbrev src := MUB6Joint.PilotBox.Seed2598.tables
private abbrev inverse := TangentArithmetic.Seed2598.inverse
private abbrev u := Group00.seed2598.frame
private abbrev m := Group00FrameData.frame2598

open MixedCoefficient (quarter)

/-- The signed products of the original horizontal chart and frozen normal columns. -/
def product : ProjectedTensorBox.Products 84 :=
  MixedCoefficient.numerators (corrected u m) expanded

/-- The horizontal and normal denominators before introducing the center and projection scales. -/
def den : ℤ := correctedScale u * xscale

private theorem weights (i : Fin 21) (p : Fin 30) :
    inverse i p = SplitMixedProjectionLiteral2598.weight i p := by
  revert p
  fin_cases i <;> decide +kernel

private theorem verified_scale : ProjectedTensorBox.scale den = SplitMixedProjectionLiteral2598.denominator := by
  decide +kernel

private theorem projected_check (i : Fin 21) (j : Fin 84) :
    (∑ p, inverse i p * MixedChannelData2598.entry MixedChannelData2598.midpointData p.val j.val) *
        FrobeniusSplitOperatorMixed2598.scale =
      FrobeniusSplitOperatorMixed2598.midpoint i j * ProjectedTensorBox.scale den ∧
    (∑ p, absInt (inverse i p) * MixedChannelData2598.entry MixedChannelData2598.widthData p.val j.val) *
        FrobeniusSplitOperatorMixed2598.widthScale =
      FrobeniusSplitOperatorMixed2598.width i j * ProjectedTensorBox.scale den := by
  simp only [weights, verified_scale]
  simpa only [SplitMixedProjectionLiteral2598.Matches, List.sum_ofFn, absInt,
    FrobeniusSplitOperatorMixed2598.midpoint, FrobeniusSplitOperatorMixed2598.width,
    FrobeniusSplitOperatorMixed2598.widthScale, FrobeniusSplitOperatorMixed2598.scale,
    Matrix.of_apply] using SplitMixedProjectionLiteral2598.checked i j

private theorem matches (i : Fin 21) (j : Fin 84) :
    ProjectedTensorBox.midpoint src inverse product quarter i j * FrobeniusSplitOperatorMixed2598.scale =
      FrobeniusSplitOperatorMixed2598.midpoint i j * ProjectedTensorBox.scale den ∧
    ProjectedTensorBox.width src inverse product quarter i j * FrobeniusSplitOperatorMixed2598.widthScale =
      FrobeniusSplitOperatorMixed2598.width i j * ProjectedTensorBox.scale den := by
  rw [ProjectionChannels.midpoint, ProjectionChannels.width]
  change (∑ p, inverse i p * ProjectionChannels.rowMid MixedChannelCheck2598.source
      MixedChannelCheck2598.product MixedChannelCheck2598.channel p j) * _ = _ ∧
    (∑ p, absInt (inverse i p) * ProjectionChannels.rowWidth MixedChannelCheck2598.source
      MixedChannelCheck2598.product MixedChannelCheck2598.channel p j) * _ = _
  simp only [MixedChannelCheck2598.mid_eq, MixedChannelCheck2598.width_eq]
  exact projected_check i j

/-- The actual mixed derivative entries lie in the exact box used by the complement factor. -/
theorem in_box (h : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box src (1/2^26) i k).Mem (h i k)) (i : Fin 21) (j : Fin 84) :
    |ProjectedTensorBox.physical h inverse product quarter den i j -
      (FrobeniusSplitOperatorMixed2598.midpoint i j : ℝ) / (FrobeniusSplitOperatorMixed2598.scale : ℝ)| ≤
      (FrobeniusSplitOperatorMixed2598.width i j : ℝ) / (FrobeniusSplitOperatorMixed2598.widthScale : ℝ) := by
  have base := ProjectedTensorBox.entry_mem src h inside TangentArithmetic.Seed2598.scaled_weights
    inverse product quarter den (by decide +kernel) i j
  have d : (0 : ℝ) < ProjectedTensorBox.scale den := by
    exact_mod_cast (show 0 < ProjectedTensorBox.scale den by decide +kernel)
  have sm : (0 : ℝ) < FrobeniusSplitOperatorMixed2598.scale := by
    exact_mod_cast (show 0 < FrobeniusSplitOperatorMixed2598.scale by decide +kernel)
  have sw : (0 : ℝ) < FrobeniusSplitOperatorMixed2598.widthScale := by
    exact_mod_cast (show 0 < FrobeniusSplitOperatorMixed2598.widthScale by decide +kernel)
  have mid_eq : (ProjectedTensorBox.midpoint src inverse product quarter i j : ℝ) /
      (ProjectedTensorBox.scale den : ℝ) =
      (FrobeniusSplitOperatorMixed2598.midpoint i j : ℝ) / (FrobeniusSplitOperatorMixed2598.scale : ℝ) :=
    (div_eq_div_iff d.ne' sm.ne').mpr (by exact_mod_cast (matches i j).1)
  have width_eq : (ProjectedTensorBox.width src inverse product quarter i j : ℝ) /
      (ProjectedTensorBox.scale den : ℝ) =
      (FrobeniusSplitOperatorMixed2598.width i j : ℝ) / (FrobeniusSplitOperatorMixed2598.widthScale : ℝ) :=
    (div_eq_div_iff d.ne' sw.ne').mpr (by exact_mod_cast (matches i j).2)
  rw [mid_eq, width_eq] at base
  exact base

/-- On the physical center enclosure, the projected mixed tensor has the published certified norm. -/
theorem op_bound (h : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box src (1/2^26) i k).Mem (h i k)) (x : EuclideanSpace ℝ (Fin 84)) :
    ‖Matrix.toEuclideanLin (ProjectedTensorBox.physical h inverse product quarter den) x‖ ≤
      (1098777/65536 : ℝ) * ‖x‖ := by
  have bound := FrobeniusSplitOperatorMixed2598.operator_bound _ (in_box h inside) x
  exact bound

/-- The certified real operator bounds the mixed Gram term on the original phase frames. -/
theorem projected_second (h : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box src (1/2^26) i k).Mem (h i k))
    (p : EuclideanSpace ℝ (Fin 4)) (z : EuclideanSpace ℝ (Fin 21)) :
    ‖QatlibOpenQuestions.MUB6.SeedAtlas.HigherJets.project (TangentDefect.leftMatrix inverse)
      (QatlibOpenQuestions.MUB6.SeedAtlas.GramVariation.bilinear
        (fun i k => -MixedCoefficient.products h i k)
        (MixedTensor.along (MixedCoefficient.frame (corrected u m) (correctedScale u)) p)
        (MixedTensor.along (MixedCoefficient.frame expanded xscale) z))‖ ≤
          (1098777/65536 : ℝ) * ‖p‖ * ‖z‖ := by
  apply MixedTensor.norm_le _ _ _ _ (ProjectedTensorBox.physical h inverse product quarter den)
  · intro i j out
    exact MixedCoefficient.column h inverse (corrected u m) expanded (correctedScale u) xscale
      (by decide +kernel) (by decide +kernel) i j out
  · exact op_bound h inside

#print axioms projected_second
#print axioms op_bound
run_cmd do
  for decl in #[``op_bound, ``projected_second] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.SplitMixedBinding2598
