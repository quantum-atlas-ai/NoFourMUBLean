module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003TrueQuadratic
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericProjectionCancellation
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericPhysicalResidual
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix Metric

namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed3
open QatlibOpenQuestions.MUB6.SeedSide
open Center Trig.Record0003
open NormalBasis (Cell frame)
open NormalGram (K N lift)
open NormalGram.Seed0 (canonicalLeft)
open ExactCenterGram (H6 normalJac pack)
open ExactCenterGram.Seed3.TangentPhysicalBridge (physical_left)
open ForcedCompletion.Seed3 (actualH)
open FirstTangent (jac)
open FirstTangent.Seed3 (tangent)
open HessianTensorTransport (dyad)
open PhysicalNormalMap (Parameters)
open GenericFirstPredictorJets (gramWeights)
open GramVariation (bilinear)
open GramContinuation (Phase)

/-- The first ray derivative cancels at the actual physical chart. -/
theorem projected_first_cancel (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε)
    (p : Parameters) :
    canonicalLeft (normalJac (actualH h v))*ᵥ
      (jac (actualH h v)*ᵥ(tangent (actualH h v)*ᵥ(fun j=>p j)))=0 := by
  exact GenericProjectionCancellation.tangent_direction_cancel (actualH h v)
    (lift SourceData.Seed3.frame) (canonicalLeft (normalJac (actualH h v)))
    (physical_left h v hh hv) (fun j=>p j)

theorem tensor_true_vector (h v : Space) (p : Parameters) :
    (frame*trueNormalTensor h v)*ᵥ(fun j=>dyad p j)=trueVector h v p := by
  rw [←Matrix.mulVec_mulVec, trueNormalTensor, Matrix.neg_mulVec,
    ←Matrix.mulVec_mulVec, tensor_on_line, Matrix.mulVec_neg]
  rfl

/-- The same actual tensor that supplies the normal predictor cancels the
second derivative; no numerical cancellation or proposal replacement. -/
theorem projected_second_cancel (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε)
    (p : Parameters) :
    canonicalLeft (normalJac (actualH h v))*ᵥ
      (jac (actualH h v)*ᵥ((frame*trueNormalTensor h v)*ᵥ(fun j=>dyad p j))+
        pack (bilinear (fun i k=> -gramWeights (actualH h v) i k)
          (phaseOf (tangent (actualH h v)*ᵥ(fun j=>p j)))
          (phaseOf (tangent (actualH h v)*ᵥ(fun j=>p j)))))=0 := by
  rw [tensor_true_vector]
  have weights : (fun i k=> -gramWeights (actualH h v) i k) =
      physicalWeights (actualH h v) := by
    funext i k
    simp only [gramWeights,physicalWeights,neg_mul]
  rw [weights]
  exact GenericProjectionCancellation.acceleration_cancel (actualH h v)
    (canonicalLeft (normalJac (actualH h v))) (physical_left h v hh hv)
    (secondAlong h v (tangent (actualH h v)) p)

/-- Bind the true physical projected map to the same horizontal phase chart
used by the original whole-ball continuation. -/
theorem frozen_projection_eq (h v : Space) (q : Phase)
    (base : actualH h v = GramContinuation.phaseMatrix6 q) :
    GenericPhysicalRay.F (actualH h v) (canonicalLeft (normalJac (actualH h v)))
      (tangent (actualH h v)) (trueNormalTensor h v) =
      MatchedChart.projectionWith .direct (canonicalLeft (normalJac (actualH h v)))
        (NormalBasis.horizontal q)
        (SourceChartCoordinates.tangentColumn (lift SourceData.Seed3.frame)
          (FirstTangent.Seed3.normalCoefficients h v))
        (SourceChartCoordinates.quadraticColumn (HessianTensorTransport.coefficients (trueNormalTensor h v))) := by
  have weights : gramWeights (actualH h v) = ProjectedGram.centerWeights (NormalBasis.horizontal q) := by
    funext i k
    exact (PublishedProjection.frozen_weights q _ base (ForcedCompletion.Seed3.actual_first_column h v) i k).symm
  funext x
  rw [GenericPhysicalRay.F, MatchedChart.projectionWith, weights, FirstTangent.Seed3.source_columns]
  rfl

#print axioms projected_first_cancel
#print axioms projected_second_cancel
run_cmd do
  for n in [``projected_first_cancel,``projected_second_cancel,``frozen_projection_eq] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed3
