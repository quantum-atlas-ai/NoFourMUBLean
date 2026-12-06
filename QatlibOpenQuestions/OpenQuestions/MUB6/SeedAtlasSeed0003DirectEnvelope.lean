module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003ProjectionCancellation
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003UnitJets
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericDirectTube
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003DirectBudget
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix Metric Set

namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed3
open QatlibOpenQuestions.MUB6.SeedSide
open Center Trig.Record0003
open NormalBasis (Cell frame frameBound normalColumn)
open NormalGram (lift)
open NormalGram.Seed0 (canonicalLeft)
open ExactCenterGram (H6 normalJac)
open ExactCenterGram.Seed3.TangentPhysicalBridge (physical_left physical_inverse_norm)
open ForcedCompletion.Seed3 (actualH)
open FirstTangent.Seed3 (tangent)
open GramContinuation (Phase)
open PhysicalNormalMap (Parameters)
open ProjectedPredictor (Normal)
open MatchedPhaseError (flatten)
open GenericPhysicalRay (F lineJet phaseColumns)
open HessianTensorTransport (dyad coefficients)
open SourceChartCoordinates (quadraticColumn)
open WholeBall.Seed3 (directBudget directRate)

private theorem phaseColumn_action (A : Matrix Cell (Fin 4) ℝ) (p : Parameters) :
    MatchedPhaseError.tangent (phaseColumns A) p = phaseOf (A*ᵥ(fun j=>p j)) := by
  ext i k
  simp only [MatchedPhaseError.tangent,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    phaseColumns,phaseOf,mulVec,dotProduct]
  exact Finset.sum_congr rfl (fun j _=>mul_comm _ _)

private theorem actual_line (h v : Space) (p : Parameters) (n : Fin 6) (t : ℝ) :
    lineJet (actualH h v) (canonicalLeft (normalJac (actualH h v)))
      (tangent (actualH h v)) (trueNormalTensor h v) p n t =
      ProjectedPredictor.projected (canonicalLeft (normalJac (actualH h v)))
        (RawThird.centerWeights (actualH h v)) (GramVariation.delta (UnitJets.A h v p))
        (GramVariation.delta (UnitJets.B h v p)) n t := by
  unfold lineJet GenericFirstPredictorJets.projectedJet
  rw [tensor_true_vector]
  rfl

/-- The whole-ball residual of the actual projected equation, at the original
publication radius, follows from the checked direction derivatives. -/
theorem direct_residual (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε)
    (flat : ∀ i k, ‖actualH h v i k‖=1) (gram : actualH h v*(actualH h v)ᴴ=(6:ℂ)•1)
    (p : Parameters) (hp : p∈closedBall 0 (directBudget.r:ℝ)) :
    ‖F (actualH h v) (canonicalLeft (normalJac (actualH h v)))
      (tangent (actualH h v)) (trueNormalTensor h v) (p,0)‖≤(directBudget.residual:ℝ) := by
  have hr : (directBudget.r:ℝ) ≤ 10001/100000 := by
    have r := (Rat.cast_le (K:=ℝ)).mpr (show directBudget.r ≤ (10001/100000:ℚ) by decide +kernel)
    simpa only [Rat.cast_div,Rat.cast_ofNat] using r
  have bound := GenericPhysicalRay.full_ball_residual (actualH h v)
    (canonicalLeft (normalJac (actualH h v))) (tangent (actualH h v))
    (trueNormalTensor h v) gram (projected_first_cancel h v hh hv)
    (projected_second_cancel h v hh hv) (directBudget.r:ℝ) ((327/100)) ((473/100)) ((469/1))
    (by norm_num) (by norm_num) (by norm_num)
    (fun q unit => by rw [actual_line]; exact UnitJets.third_bound h v hh hv flat q unit)
    (fun q unit => by rw [actual_line]; exact (UnitJets.fourth_fifth h v hh hv flat q unit).1)
    (fun q unit t ht => by
      rw [actual_line]
      exact (UnitJets.fourth_fifth h v hh hv flat q unit).2 t ⟨ht.1,ht.2.trans hr⟩)
    p hp
  exact bound.trans (by
    simp only [WholeBall.Bounds.residual, Rat.cast_add, Rat.cast_mul,Rat.cast_div,Rat.cast_pow,
      Rat.cast_ofNat]
    norm_num [directBudget])

/-- Direct normal differential bound on the entire calibrated normal tube;
the left inverse is evaluated at the actual physical center. -/
theorem direct_jacobian (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε)
    (flat : ∀ i k, ‖actualH h v i k‖=1)
    (p : Parameters) (hp : p∈closedBall 0 (directBudget.r:ℝ))
    (z : Normal) (hz : z∈closedBall 0 (directBudget.tau:ℝ)) :
    ‖ContinuousLinearMap.id ℝ Normal -
      fderiv ℝ (F (actualH h v) (canonicalLeft (normalJac (actualH h v)))
        (tangent (actualH h v)) (trueNormalTensor h v)) (p,z) ∘L
        ContinuousLinearMap.inr ℝ Parameters Normal‖≤(directBudget.rate:ℝ) := by
  have pr : ‖p‖ ≤ (directBudget.r:ℝ) := by simpa only [mem_closedBall,dist_zero_right] using hp
  have zr : ‖z‖ ≤ ((1381/1000000):ℝ) := by simpa [directBudget,mem_closedBall,dist_zero_right] using hz
  have tr : ‖flatten (MatchedPhaseError.tangent (phaseColumns (tangent (actualH h v))) p)‖
      ≤ (1001/1000:ℝ)*(directBudget.r:ℝ) := by
    rw [phaseColumn_action]
    exact (UnitJets.tangent_size h v hh hv p).trans (mul_le_mul_of_nonneg_left pr (by norm_num))
  have qu : ‖flatten (MatchedPhaseError.quadratic (quadraticColumn (coefficients (trueNormalTensor h v))) p)‖
      ≤ ((699/500):ℝ)*(directBudget.r:ℝ)^2 := by
    rw [true_normal_action]
    apply (UnitJets.quadratic_size h v hh hv p).trans
    
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) pr 2) (by norm_num)
  have bound := DirectDifference.direct_tube_bound (actualH h v)
    (canonicalLeft (normalJac (actualH h v))) flat (physical_left h v hh hv)
    ((141/100)) (by norm_num) (physical_inverse_norm h v hh hv)
    (phaseColumns (tangent (actualH h v))) (quadraticColumn (coefficients (trueNormalTensor h v))) p z
    ((1001/1000)*(directBudget.r:ℝ)) (((699/500))*(directBudget.r:ℝ)^2)
    ((10000000001/10000000000)) ((1381/1000000)) tr qu (by norm_num [frameBound]) zr
  change ‖ContinuousLinearMap.id ℝ Normal -
      fderiv ℝ (F (actualH h v) (canonicalLeft (normalJac (actualH h v)))
        (tangent (actualH h v)) (trueNormalTensor h v)) (p,z) ∘L
        ContinuousLinearMap.inr ℝ Parameters Normal‖≤_ at bound
  exact bound.trans (by rw [WholeBall.Seed3.direct_rate,WholeBall.Seed3.direct_radius]; norm_num [directRate])

#print axioms direct_residual
#print axioms direct_jacobian
run_cmd do
  for n in [``direct_residual,``direct_jacobian] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed3
