import MUB6Joint.PilotBox.PublishedTangent
import MUB6Joint.PilotBox.TangentArithmetic2569
import MUB6Joint.PilotBox.TangentArithmetic2598
import MUB6Joint.PilotBox.TangentArithmetic2634

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.PublishedTangent
open Matrix Metric
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open QatlibOpenQuestions.MUB6.SeedAtlas
open MUB6Joint.MixedFourier.Pilot (chart)
open MatchedPhaseError (flatten tangent)
open SourceChartCoordinates (TangentNormal tangentColumn)
open Envelope (directions)
open TangentArithmetic

/-- An exact horizontal tangent realizing the published chart and fitting its
original closed-ball phase budget. -/
private def Fits (i : Fin 4) (seed : Witness) (m : Matrix (Fin 4) (Fin 4) ℚ) : Prop :=
  ∃ a : TangentNormal,
    let U := tangentColumn ((Rat.castHom ℝ).mapMatrix (chart i).frame) a
    (∀ j, U j = TangentCoordinates.ofScaled (corrected seed.frame m) (correctedScale seed.frame) j) ∧
    ∀ p ∈ closedBall 0 (seed.radius : ℝ),
      ‖flatten (tangent U p) - flatten (tangent (directions seed) p)‖ ≤
        (seed.radius : ℝ) * (1 / 1073741824 : ℝ)

private theorem of_arithmetic (i : Fin 4) (seed : Witness) (m : Matrix (Fin 4) (Fin 4) ℚ)
    (chart_eq : (chart i).frame = m)
    (realized : ∃ a : TangentNormal, ∀ j,
      tangentColumn (fun i k => (m i k : ℝ)) a j =
        TangentCoordinates.ofScaled (corrected seed.frame m) (correctedScale seed.frame) j)
    (positive_den : 0 < seed.frame.den) (positive_scale : 0 < correctedScale seed.frame)
    (budget : (∑ k : Fin 4, correctionColumn seed.frame m k) * (2^30 : ℤ)^2 ≤
      (correctedScale seed.frame)^2) : Fits i seed m := by
  obtain ⟨a, ha⟩ := realized
  let U := tangentColumn ((Rat.castHom ℝ).mapMatrix (chart i).frame) a
  have columns : U = TangentCoordinates.ofScaled (corrected seed.frame m)
      (correctedScale seed.frame) := by
    funext j
    change tangentColumn ((Rat.castHom ℝ).mapMatrix (chart i).frame) a j = _
    rw [chart_eq]
    exact ha j
  refine ⟨a, fun j => congrFun columns j, ?_⟩
  intro p hp
  change ‖flatten (tangent U p) - flatten (tangent (directions seed) p)‖ ≤ _
  rw [columns]
  have delta := TangentAdjustment.corrected_le seed.frame m positive_den positive_scale budget p
  have norm_p : ‖p‖ ≤ (seed.radius : ℝ) := by
    simpa only [mem_closedBall, dist_zero_right] using hp
  refine delta.trans ?_
  rw [mul_comm (seed.radius : ℝ)]
  exact mul_le_mul_of_nonneg_left norm_p (by norm_num)

/-- The corrected tangent of seed 2569 realizes the original parameter chart and phase budget. -/
theorem seed2569 : Fits 1 Group00.seed2569 Group00FrameData.frame2569 :=
  of_arithmetic 1 _ _ (sourceFrame 1) TangentArithmetic.Seed2569.chart_tangent
    (by decide +kernel) TangentArithmetic.Seed2569.scale_pos TangentArithmetic.Seed2569.adjustment

/-- The corrected tangent of seed 2598 realizes the original parameter chart and phase budget. -/
theorem seed2598 : Fits 2 Group00.seed2598 Group00FrameData.frame2598 :=
  of_arithmetic 2 _ _ (sourceFrame 2) TangentArithmetic.Seed2598.chart_tangent
    (by decide +kernel) TangentArithmetic.Seed2598.scale_pos TangentArithmetic.Seed2598.adjustment

/-- The corrected tangent of seed 2634 realizes the original parameter chart and phase budget. -/
theorem seed2634 : Fits 3 Group00.seed2634 Group00FrameData.frame2634 :=
  of_arithmetic 3 _ _ (sourceFrame 3) TangentArithmetic.Seed2634.chart_tangent
    (by decide +kernel) TangentArithmetic.Seed2634.scale_pos TangentArithmetic.Seed2634.adjustment

#print axioms seed2569
#print axioms seed2598
#print axioms seed2634
run_cmd do
  for decl in [``seed2569, ``seed2598, ``seed2634] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.PublishedTangent
