module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstRayResidual
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasProjectedRay
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstActualEnclosure
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-!
# The projected residual on the full released seed-zero parameter ball
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstCubic
open Matrix Metric StoredJacobian
open QatlibOpenQuestions.MUB6.SeedSide
open Center.Seed0
open PhysicalNormalMap (Parameters)
open WholeBall.Seed0 (calibrated)
open FirstPredictorOrigin (lineJet)
open ForcedCompletion.Seed0 (actualH)
open FirstActualEnclosure (normalMap linearPart quadraticPart)

/-- The normal equation of the actual first chart at zero correction uses exactly the
velocity, curvature and projection of the Taylor-certified ray. -/
private theorem physical_ray (h v : Space) (p : Parameters) (t : ℝ) :
    normalMap h v (t • p, 0) = lineJet h v p 0 t := by
  rw [normalMap, PhysicalNormalMap.equation_ray, FirstPredictorOrigin.lineJet_in_source_coordinates]
  have columns : linearPart h v = FirstHessian.columnPhases (FirstTangent.tangent (actualH h v)) :=
    FirstTangent.source_columns h v
  rw [columns]
  rfl

/-- At a physical center with orthogonal rows, the released four-parameter ball
satisfies the origin-residual requirement of the direct normal contraction. -/
theorem full_ball_residual (h v : Space)
    (hh : h ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) vertical.ε)
    (flat : ∀ i k, ‖actualH h v i k‖ = 1)
    (gram : actualH h v * (actualH h v)ᴴ = (6 : ℂ) • 1)
    (p : Parameters) (hp : p ∈ closedBall 0 (calibrated.r : ℝ)) :
    ‖normalMap h v (p, 0)‖ ≤ (WholeBall.Seed0.DirectTube.residual : ℝ) := by
  have e4 : (calibrated.t4 : ℝ) = 110 := by norm_num [calibrated]
  have e5 : (calibrated.l5 : ℝ) = 500 := by norm_num [calibrated]
  have r0 : 0 ≤ (calibrated.r : ℝ) := (norm_nonneg p).trans (by simpa only [mem_closedBall, dist_zero_right] using hp)
  have budget : (WholeBall.Seed0.DirectTube.residual : ℝ) =
      16/5*(calibrated.r : ℝ)^3/6 + 110*(calibrated.r : ℝ)^4/24 +
      500*(calibrated.r : ℝ)^5/120 := by
    simp only [WholeBall.Seed0.DirectTube.residual, Rat.cast_add, Rat.cast_div,
      Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, e4, e5]
    norm_num [WholeBall.Seed0.DirectTube.cubic]
  rw [budget]
  by_cases zero : p = 0
  · subst p
    have eq := physical_ray h v (0 : Parameters) 0
    simp only [zero_smul] at eq
    rw [eq, value_zero h v 0 gram, norm_zero]
    positivity
  · let dir := NormedSpace.normalize p
    have unit : ‖dir‖ = 1 := NormedSpace.norm_normalize zero
    have radius : ‖p‖ ≤ (calibrated.r : ℝ) := by simpa only [mem_closedBall, dist_zero_right] using hp
    have bound := ray_residual h v hh hv flat gram dir unit ‖p‖ ⟨norm_nonneg _, radius⟩
    rw [e4, e5] at bound
    have eq := physical_ray h v dir ‖p‖
    rw [show ‖p‖ • dir = p from NormedSpace.norm_smul_normalize _] at eq
    rw [eq]
    exact bound.trans (by gcongr)

end QatlibOpenQuestions.MUB6.SeedAtlas.FirstCubic
