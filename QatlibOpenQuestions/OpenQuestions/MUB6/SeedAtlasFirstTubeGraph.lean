module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstTubeResidual
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstDirectJacobian
import Lean.Util.CollectAxioms

/-!
# Analytic branch of the first true projected equation on the released radius
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstCubic
open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide
open Center.Seed0 ForcedCompletion.Seed0
open FirstActualEnclosure (normalMap)
open PhysicalNormalMap (Parameters)
open ProjectedPredictor (Normal)
open WholeBall.Seed0

/-- Package the independently established direct rate in the scalar interface
of the analytic graph lemma. Its radius, residual and phase error are unchanged
from those of the direct-tube computation. -/
def directBounds : WholeBall.Bounds :=
  {calibrated with
    tau := DirectTube.tube
    t3 := DirectTube.cubic
    c := DirectTube.rate / calibrated.r
    a2 := 0
    l3a := 0
    d := 0
    l3 := 0}

/-- The exact scalar graph test holds for the very same tube, rate and residual
used by the two estimates of the physical normal equation. -/
theorem direct_bounds_spec :
    directBounds.passes = true ∧ directBounds.rate = DirectTube.rate ∧
    directBounds.residual = DirectTube.residual ∧ directBounds.error = DirectTube.storedError := by
  decide +kernel

/-- For any physical pair of center roots of seed zero, the actual 21-component
equation has a continuous zero on the entire published ball, analytic in its interior. -/
theorem full_ball_graph (h v : Space)
    (hh : h ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) vertical.ε)
    (flat : ∀ i k, ‖actualH h v i k‖ = 1)
    (gram : actualH h v * (actualH h v)ᴴ = (6 : ℂ) • 1) :
    ∃ f : Parameters → Normal,
      (∀ p ∈ closedBall 0 (calibrated.r : ℝ),
        f p ∈ ball 0 (DirectTube.tube : ℝ) ∧ normalMap h v (p, f p) = 0) ∧
      ContinuousOn f (closedBall 0 (calibrated.r : ℝ)) ∧
      AnalyticOnNhd ℝ f (ball 0 (calibrated.r : ℝ)) := by
  apply directBounds.analytic_graph direct_bounds_spec.1 (normalMap h v)
  · intro _ _ _ _
    exact (PhysicalNormalMap.joint_smooth _ _ _ _ _).contDiffAt
  · intro p hp z hz
    rw [direct_bounds_spec.2.1]
    exact DirectDifference.first_jacobian_bound h v hh hv p hp z hz
  · intro p hp
    rw [direct_bounds_spec.2.2.1]
    exact full_ball_residual h v hh hv flat gram p hp

end QatlibOpenQuestions.MUB6.SeedAtlas.FirstCubic
