import MUB6Joint.Mixed.Group00Charts
import MUB6Joint.PilotBox.Envelope
import MUB6Joint.PilotBox.TangentArithmetic2346
import MUB6Joint.PilotBox.TangentAdjustment
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.PublishedTangent
open Matrix Metric
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open QatlibOpenQuestions.MUB6.SeedAtlas
open MUB6Joint.MixedFourier.Pilot (chart)
open MatchedPhaseError (flatten tangent)
open PhysicalNormalMap (Parameters)
open SourceChartCoordinates (TangentNormal tangentColumn)
open Envelope (directions)
open TangentArithmetic

/-- The four frames in the integer tangent checks agree with the original ordered source charts. -/
theorem sourceFrame (i : Fin 4) :
    (chart i).frame = (![Group00FrameData.frame2346, Group00FrameData.frame2569,
      Group00FrameData.frame2598, Group00FrameData.frame2634] : Fin 4 → Matrix (Fin 4) (Fin 4) ℚ) i := by
  fin_cases i <;> rfl

/-- The corrected tangent realizes precisely the original parameter map and keeps
the stated phase error allocation on the whole published seed-2346 ball. -/
theorem seed2346 : ∃ a : TangentNormal,
    let U := tangentColumn ((Rat.castHom ℝ).mapMatrix (chart 0).frame) a
    (∀ j, U j = TangentCoordinates.ofScaled
      (corrected Group00.seed2346.frame Group00FrameData.frame2346)
      (correctedScale Group00.seed2346.frame) j) ∧
    ∀ p ∈ closedBall 0 (Group00.seed2346.radius : ℝ),
      ‖flatten (tangent U p) - flatten (tangent (directions Group00.seed2346) p)‖ ≤
        (Group00.seed2346.radius : ℝ) * (1 / 1073741824 : ℝ) := by
  obtain ⟨a, ha⟩ := TangentArithmetic.Seed2346.chart_tangent
  let U := tangentColumn ((Rat.castHom ℝ).mapMatrix (chart 0).frame) a
  have eq :
      U = TangentCoordinates.ofScaled (corrected Group00.seed2346.frame Group00FrameData.frame2346)
        (correctedScale Group00.seed2346.frame) := by
    funext j
    change tangentColumn ((Rat.castHom ℝ).mapMatrix (chart 0).frame) a j = _
    rw [sourceFrame]
    exact ha j
  refine ⟨a, fun j => congrFun eq j, ?_⟩
  intro p hp
  change ‖flatten (tangent U p) - flatten (tangent (directions Group00.seed2346) p)‖ ≤ _
  rw [eq]
  have delta := TangentAdjustment.corrected_le Group00.seed2346.frame Group00FrameData.frame2346
    (by decide +kernel) TangentArithmetic.Seed2346.scale_pos TangentArithmetic.Seed2346.adjustment p
  have norm_p : ‖p‖ ≤ (Group00.seed2346.radius : ℝ) := by
    simpa only [mem_closedBall, dist_zero_right] using hp
  change _ ≤ (Group00.seed2346.radius : ℝ) * (1 / 1073741824 : ℝ)
  refine delta.trans ?_
  rw [mul_comm (Group00.seed2346.radius : ℝ)]
  exact mul_le_mul_of_nonneg_left norm_p (by norm_num)

#print axioms sourceFrame
#print axioms seed2346
run_cmd do
  for n in [``sourceFrame,``seed2346] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.PublishedTangent
