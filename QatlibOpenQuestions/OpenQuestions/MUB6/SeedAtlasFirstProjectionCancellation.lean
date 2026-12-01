module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasTrueSourceQuadratic
import Lean.Util.CollectAxioms

/-!
# Vanishing of the first two projected center tensors for the genuine source predictor
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

open Matrix Metric
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstPredictorOrigin

open QatlibOpenQuestions.MUB6.SeedSide
open Center.Seed0
open ForcedCompletion.Seed0 (actualH)
open NormalBasis (frame)
open NormalGram.Seed0 (canonicalLeft)
open ExactCenterGram (normalJac exact_center_gram)
open FirstTangent (jac jac_frame tangent seedFrame)
open FirstHessian (trueNormalTensor secondTensor)

private theorem tangent_cancel {c a n b k : Type*} [Fintype c] [Fintype a] [Fintype n] [Fintype k]
    [DecidableEq n] (W : Matrix n k ℝ) (J : Matrix k c ℝ) (X : Matrix c n ℝ)
    (V : Matrix c a ℝ) (M : Matrix a b ℝ) (hi : (W*J)*X=1) :
    (W*J)*((V-X*(W*(J*V)))*M)=0 := by
  rw [← Matrix.mul_assoc,Matrix.mul_sub,← Matrix.mul_assoc (W*J) X,hi,Matrix.one_mul,
    Matrix.mul_assoc W J,sub_self,Matrix.zero_mul]

private theorem acceleration_cancel {c n b k : Type*} [Fintype c] [Fintype n] [Fintype k]
    [DecidableEq n] (W : Matrix n k ℝ) (J : Matrix k c ℝ) (X : Matrix c n ℝ)
    (S : Matrix k b ℝ) (hi : (W*J)*X=1) :
    W*(J*(X*(-(W*S)))+S)=0 := by
  rw [Matrix.mul_add,← Matrix.mul_assoc W J,← Matrix.mul_assoc (W*J) X,hi,Matrix.one_mul,
    neg_add_cancel]

/-- These are the four true tangent columns at any actual center in the two source root boxes. -/
theorem projected_tangent (h v : Space)
    (hh : h ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) vertical.ε) :
    canonicalLeft (normalJac (actualH h v)) * jac (actualH h v) * tangent (actualH h v) = 0 := by
  apply tangent_cancel
  rw [Matrix.mul_assoc,jac_frame]
  exact (exact_center_gram h v hh hv).2.2

/-- All sixteen ordered second-coordinate coefficients vanish after the same physical projection. -/
theorem projected_acceleration (h v : Space)
    (hh : h ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) vertical.ε) :
    canonicalLeft (normalJac (actualH h v)) *
      (jac (actualH h v)*(frame*trueNormalTensor h v) +
       secondTensor (HessianWeights.physical h v) (tangent (actualH h v)) (tangent (actualH h v))) = 0 := by
  apply acceleration_cancel
  rw [Matrix.mul_assoc,jac_frame]
  exact (exact_center_gram h v hh hv).2.2

#print axioms projected_tangent
#print axioms projected_acceleration

open Lean in
run_cmd do
  for n in #[``projected_tangent, ``projected_acceleration] do
    for a in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "{n} imports {a}"

end QatlibOpenQuestions.MUB6.SeedAtlas.FirstPredictorOrigin
