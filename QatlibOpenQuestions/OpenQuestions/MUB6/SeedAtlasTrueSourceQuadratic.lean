module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPackedHessianTensor
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasQuadraticResidualAction
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasQuadraticResidualFrames
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Size of the actual second normal correction at a source-certified first center
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix Metric
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian
open QatlibOpenQuestions.MUB6.SeedSide
open Center.Seed0
open NormalBasis (Cell frame normalColumn normalCombination)
open StoredJacobian (rowIndex rows isImag)
open NormalGram (K)
open NormalGram.Seed0 (length length_add canonicalLeft)
open ExactCenterGram (normalJac)
open ForcedCompletion.Seed0 (actualH)
open FirstTangent (tangent proposalFrame jac jac_mul)
open PhysicalNormalMap (Parameters)
open HessianTensorTransport (order dyad coefficients)
open SourceChartCoordinates (quadraticColumn)
open MatchedPhaseError (quadratic flatten)
open QuadraticProposal (frameResidual rowDifference secondWeight physicalHessian physicalFirst leftParam rightParam)

theorem frame_proposal_lookup (p : Cell) (j : Fin 16) : (frame*proposal) p j = physicalHessian p j := by
  simp only [Matrix.mul_apply,physicalHessian,quadraticColumn,normalCombination,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,coefficients,QuadraticProposal.source_idx]
  exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

private theorem scalar_source (h v : Space) (i : K) (k : Fin 6) :
    scalarWeight (HessianWeights.physical h v) i k = secondWeight (actualH h v) i k := by
  simp [scalarWeight,secondWeight,HessianWeights.physical,neg_mul]

theorem tensor_residual_identity (h v : Space) :
    frameResidual (actualH h v) =
      secondTensor (HessianWeights.physical h v) proposalFrame proposalFrame +
      jac (actualH h v)*(frame*proposal) := by
  ext i j
  have first : secondTensor (HessianWeights.physical h v) proposalFrame proposalFrame i j =
      ∑ k, secondWeight (actualH h v) i k*rowDifference physicalFirst i k (leftParam j)*
        rowDifference physicalFirst i k (rightParam j) := by
    rw [secondTensor,← QuadraticProposal.source_parameter_order j,packed_bilinear]
    simp only [scalar_source]
    rfl
  have last : (jac (actualH h v)*(frame*proposal)) i j =
      ∑ k, ExactCenterGram.weighted (actualH h v) i k*rowDifference physicalHessian i k j := by
    rw [jac_mul]
    simp only [rowDifference,frame_proposal_lookup]
  rw [frameResidual,Finset.sum_add_distrib,Matrix.add_apply,first,last]

theorem source_residual_action (h v : Space)
    (hh : h ∈ closedBall (rationalPoint horizontalCenter) Center.Seed0.horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) Center.Seed0.vertical.ε) (p : Parameters) :
    length (candidateResidual h v p) ≤ (201/10^6:ℝ)*‖p‖^2 := by
  let M := frameResidual (actualH h v)
  have bound := QuadraticProposal.physical_line_bound M (QuadraticProposal.true_center_frame_entry h v hh hv) p
  have e : M *ᵥ (fun j => dyad p j) = candidateResidual h v p := by
    rw [show M = _ from tensor_residual_identity h v,Matrix.add_mulVec,tensor_on_line]
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    exact add_comm _ _
  have nr : ‖QuadraticProposal.applyDyad M p‖ = length (M *ᵥ (fun j => dyad p j)) := by
    change ‖QuadraticProposal.applyDyad M p‖ = Real.sqrt (∑ k,(QuadraticProposal.applyDyad M p k)^2)
    rw [← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]
  rwa [nr,e] at bound

/-- The actual published true normal coefficients are -W times the raw second Gram tensor on Ue. -/
noncomputable def trueNormalTensor (h v : Space) : HessianTensorTransport.Coeffs :=
  -(canonicalLeft (normalJac (actualH h v))*secondTensor (HessianWeights.physical h v)
    (tangent (actualH h v)) (tangent (actualH h v)))

private theorem image_normal (z : Fin 21 → ℝ) : normalCombination z = phaseOf (frame *ᵥ z) := by
  ext i k
  simp only [phaseOf,normalCombination,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mulVec,dotProduct,frame]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

theorem true_normal_action (h v : Space) (p : Parameters) :
    quadratic (quadraticColumn (coefficients (trueNormalTensor h v))) p = phaseOf (trueVector h v p) := by
  rw [HessianTensorTransport.action,image_normal,trueNormalTensor,Matrix.neg_mulVec,
    ← Matrix.mulVec_mulVec,tensor_on_line,Matrix.mulVec_neg]
  rfl

theorem true_source_discrepancy (h v : Space)
    (hh : h ∈ closedBall (rationalPoint horizontalCenter) Center.Seed0.horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) Center.Seed0.vertical.ε) (p : Parameters) :
    ‖flatten (quadratic (quadraticColumn (coefficients (trueNormalTensor h v))) p) -
      flatten (quadratic (quadraticColumn (coefficients proposal)) p)‖ ≤ (quadraticError:ℝ)*‖p‖^2 := by
  rw [true_normal_action,HessianTensorTransport.action,image_normal,← map_sub]
  change ‖flatten (phaseOf (trueVector h v p-proposedVector p))‖ ≤ _
  rw [phaseOf_length]
  exact true_vector_error h v hh hv p (source_residual_action h v hh hv p)

/-- The same real tensor has a homogeneous bound, including at unit directions used by the
third through fifth predictor jets. -/
theorem true_source_quadratic_direction (h v : Space)
    (hh : h ∈ closedBall (rationalPoint horizontalCenter) Center.Seed0.horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) Center.Seed0.vertical.ε) (p : Parameters) :
    ‖flatten (quadratic (quadraticColumn (coefficients (trueNormalTensor h v))) p)‖ ≤
      (1319/1000:ℝ)*‖p‖^2 := by
  let a := flatten (quadratic (quadraticColumn (coefficients (trueNormalTensor h v))) p)
  let b := flatten (quadratic (quadraticColumn (coefficients proposal)) p)
  have e : ‖a‖ ≤ ‖a-b‖ + ‖b‖ := by simpa only [sub_add_cancel] using norm_add_le (a-b) b
  apply e.trans
  apply (add_le_add (true_source_discrepancy h v hh hv p) (physical_proposal_bound p)).trans
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num [quadraticError]) (sq_nonneg _)

theorem true_source_hessian (h v : Space)
    (hh : h ∈ closedBall (rationalPoint horizontalCenter) Center.Seed0.horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) Center.Seed0.vertical.ε) (p : Parameters)
    (hp : p ∈ closedBall 0 (WholeBall.Seed0.calibrated.r:ℝ)) :
    ‖flatten (quadratic (quadraticColumn (coefficients (trueNormalTensor h v))) p)‖ ≤
      (WholeBall.Seed0.calibrated.beta:ℝ)*(WholeBall.Seed0.calibrated.r:ℝ)^2 := by
  exact true_quadratic_on_ball _ p hp (true_source_discrepancy h v hh hv p)

#print axioms true_source_hessian
run_cmd do
  for n in [``tensor_residual_identity,``source_residual_action,``true_normal_action,``true_source_discrepancy,``true_source_quadratic_direction,``true_source_hessian] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "{n} uses {ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian
