module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasDirectNormalDerivative
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstActualEnclosure
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasTrueTangentSize
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasDirectTubeBudget

/-!
# The direct Jacobian bound on the complete first published normal tube
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

open Matrix Metric
namespace QatlibOpenQuestions.MUB6.SeedAtlas.DirectDifference
open QatlibOpenQuestions.MUB6.SeedSide
open Center.Seed0
open ForcedCompletion.Seed0 (actualH)
open FirstActualEnclosure (linearPart quadraticPart normalMap)
open PhysicalNormalMap (Parameters)
open ProjectedPredictor (Normal)
open NormalBasis (normalColumn frameBound)
open MatchedPhaseError (tangent quadratic flatten)
open WholeBall.Seed0

private theorem tangent_bound (h v : Space)
    (hh : h ∈ closedBall (rationalPoint horizontalCenter) Center.Seed0.horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) Center.Seed0.vertical.ε)
    (p : Parameters) (hp : p∈closedBall 0 (calibrated.r:ℝ)) :
    ‖flatten (tangent (linearPart h v) p)‖ ≤ (calibrated.u:ℝ)*(calibrated.r:ℝ) := by
  have rep : tangent (linearPart h v) p = FirstHessian.along (FirstTangent.tangent (actualH h v)) p := by
    change tangent (SourceChartCoordinates.tangentColumn (NormalGram.lift Neighborhood.Seed0.originalFrame)
      (FirstTangent.normalCoefficients h v)) p = _
    rw [FirstTangent.source_columns]
    ext i k
    simp only [tangent,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,FirstTangent.phaseColumn,
      FirstHessian.along,FirstHessian.phaseOf,Matrix.mulVec,dotProduct]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [rep,FirstHessian.along,FirstHessian.phaseOf_length]
  have b := FirstTangent.actual_tangent_operator _ _ hh hv (fun j => p j)
  have len : NormalGram.Seed0.length (fun j => p j) = ‖p‖ := by
    change Real.sqrt (∑ j, (p j)^2) = _
    rw [←EuclideanSpace.real_norm_sq_eq,Real.sqrt_sq (norm_nonneg _)]
  have pr : ‖p‖ ≤ (calibrated.r:ℝ) := by simpa only [Metric.mem_closedBall,dist_zero_right] using hp
  rw [len] at b
  exact b.trans <| mul_le_mul (by norm_num [WholeBall.Seed0.calibrated]) pr (norm_nonneg _) (by norm_num [WholeBall.Seed0.calibrated])

private theorem displacement_bound (h v : Space)
    (hh : h ∈ closedBall (rationalPoint horizontalCenter) Center.Seed0.horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) Center.Seed0.vertical.ε) (p : Parameters)
    (hp : p∈closedBall 0 (calibrated.r:ℝ)) (z : Normal) (hz : z∈closedBall 0 (DirectTube.tube:ℝ)) :
    ‖flatten (displacement (linearPart h v) (quadraticPart h v) normalColumn p z)‖ ≤
      (calibrated.u:ℝ)*(calibrated.r:ℝ)+(calibrated.beta:ℝ)*(calibrated.r:ℝ)^2/2+
        (calibrated.x:ℝ)*(DirectTube.tube:ℝ) := by
  let U := tangent (linearPart h v) p
  let H := quadratic (quadraticPart h v) p
  let X := normalLift normalColumn z
  have split : displacement (linearPart h v) (quadraticPart h v) normalColumn p z = U + (1/2:ℝ) • H + X := by
    unfold displacement ProjectedGram.phaseAt
    rw [zero_add]
    rfl
  have first : ‖flatten U‖ ≤ (calibrated.u:ℝ)*(calibrated.r:ℝ) := tangent_bound _ _ hh hv _ hp
  have second : ‖flatten H‖ ≤ (calibrated.beta:ℝ)*(calibrated.r:ℝ)^2 :=
    FirstHessian.true_source_hessian _ _ hh hv _ hp
  have third := MatchedPhaseError.normal_bound z
  have zr : ‖z‖≤(DirectTube.tube:ℝ) := by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
  have f : 0≤(frameBound:ℝ) := by norm_num [frameBound]
  have three : ‖flatten X‖ ≤ (calibrated.x:ℝ)*(DirectTube.tube:ℝ) :=
    third.trans (mul_le_mul_of_nonneg_left zr f)
  have two : ‖(1/2:ℝ) • flatten H‖ ≤ (calibrated.beta:ℝ)*(calibrated.r:ℝ)^2/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
    nlinarith only [second]
  rw [split,map_add,map_add,map_smul]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add first two)) three)

theorem first_jacobian_bound (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) Center.Seed0.horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) Center.Seed0.vertical.ε)
    (p : Parameters) (hp : p∈closedBall 0 (calibrated.r:ℝ))
    (z : Normal) (hz : z∈closedBall 0 (DirectTube.tube:ℝ)) :
    ‖ContinuousLinearMap.id ℝ Normal - fderiv ℝ (normalMap h v) (p,z) ∘L ContinuousLinearMap.inr ℝ Parameters Normal‖ ≤
      (DirectTube.rate:ℝ) := by
  have first := normalized_derivative h v hh hv (linearPart h v) (quadraticPart h v) p z
  have d := displacement_bound h v hh hv p hp z hz
  have f : 0≤(frameBound:ℝ) := by norm_num [frameBound]
  refine first.trans ?_
  have b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d (by norm_num : (0:ℝ)≤28/5)) f
  refine b.trans_eq ?_
  rw [DirectTube.rate]
  push_cast
  change _ = (28/5:ℝ)*(frameBound:ℝ)*_
  ring

end QatlibOpenQuestions.MUB6.SeedAtlas.DirectDifference
