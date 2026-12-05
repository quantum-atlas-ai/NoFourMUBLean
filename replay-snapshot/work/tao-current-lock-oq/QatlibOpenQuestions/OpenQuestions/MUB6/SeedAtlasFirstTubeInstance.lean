module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstTubeGraph
public import QatlibOpenQuestions.OpenQuestions.MUB6.PublishedFlat.SourceGerm

/-!
# A full-radius projected solution for the actual published seed-zero center
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstCubic
open Matrix Metric Filter
open scoped Topology
open QatlibOpenQuestions.MUB6.SeedSide
open Center.Seed0
open ForcedCompletion.Seed0 (actualH)
open PhysicalNormalMap (Parameters)
open ProjectedPredictor (Normal)
open FirstActualEnclosure (matrixAt matrix_zero normalMap)
open WholeBall.Seed0

/-- The released center tubes contain physical roots whose actual normal equation
has a full-radius analytic graph. No radius, jet or contraction certificate is an input. -/
theorem released_normal_graph :
    ∃ (h v : Space) (f : Parameters → Normal),
      h ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε ∧
      v ∈ closedBall (rationalPoint verticalCenter) vertical.ε ∧
      (∀ i k, ‖actualH h v i k‖ = 1) ∧
      actualH h v * (actualH h v)ᴴ = (6 : ℂ) • 1 ∧
      (∀ p ∈ closedBall 0 (calibrated.r : ℝ),
        f p ∈ ball 0 (DirectTube.tube : ℝ) ∧ normalMap h v (p, f p) = 0) ∧
      ContinuousOn f (closedBall 0 (calibrated.r : ℝ)) ∧
      AnalyticOnNhd ℝ f (ball 0 (calibrated.r : ℝ)) := by
  obtain ⟨h, v, hh, hv, _, localGram⟩ := PublishedFlat.Physical.actual_parameter_germ
  have center : (∀ i k, ‖matrixAt h v 0 i k‖ = 1) ∧
      matrixAt h v 0 * (matrixAt h v 0)ᴴ = (6 : ℂ) • 1 := localGram.self_of_nhds
  rw [matrix_zero] at center
  obtain ⟨f, spec⟩ := full_ball_graph (h 0) (v 0) hh hv center.1 center.2
  exact ⟨h 0, v 0, f, hh, hv, center.1, center.2, spec⟩

end QatlibOpenQuestions.MUB6.SeedAtlas.FirstCubic
