module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCubicPerturbation
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstInverseGap
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstProjectedJets
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstSourceJetBounds
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstCubicWeights
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

/-!
# Uniform cubic error at every real unit direction of the first physical predictor
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix Metric
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstCubic
open QatlibOpenQuestions.MUB6.SeedSide
open Center.Seed0
open GramVariation (Phase delta)
open NormalBasis (frame)
open ForcedCompletion.Seed0 (actualH centerValue midpoint_weight_error)
open PhysicalNormalMap (Parameters)
open ProjectedPredictor (Normal Coefficients projected)
open FirstPredictorOrigin (gramWeights differences lineJet)
open FirstHessian (along phaseOf phaseOf_length trueVector trueNormalTensor true_normal_action tensor_on_line
  proposal true_source_discrepancy true_source_quadratic_direction physical_proposal_bound)
open FirstTangent (tangent proposalFrame frame_directions proposal_operator actual_tangent_operator true_tangent_proposal_error)
open HigherJets (directionAt curvatureAt weightAt)
open HessianTensorTransport (coefficients dyad)
open MatchedPhaseError (flatten quadratic)
open SourceChartCoordinates (quadraticColumn)
open NormalGram.Seed0 (canonicalLeft length length_nonneg)
open ExactCenterGram (normalJac physical_inverse_norm)
open InverseProposal (wq physical_inverse_gap)

noncomputable def midpointWeights : Coefficients := gramWeights centerValue
noncomputable def candidateDirection (p : Parameters) : Phase := along proposalFrame p
noncomputable def candidateCurvature (p : Parameters) : Phase :=
  quadratic (quadraticColumn (coefficients proposal)) p

/-- The candidate uses the dyadic normal inverse, actual frozen frame, dyadic coordinate
Hessian and physical tangent proposal, and the released complex center midpoints. -/
noncomputable def candidate (p : Parameters) : Normal :=
  cubic (NormalGram.lift wq) midpointWeights (candidateDirection p) (candidateCurvature p)

theorem lineJet_physical (h v : Space) (p : Parameters) (n : Fin 6) (t : ℝ) :
    lineJet h v p n t = projected (canonicalLeft (normalJac (actualH h v))) (weightAt h v)
      (delta (directionAt h v p)) (delta (curvatureAt h v p)) n t := by
  have e : (frame*trueNormalTensor h v) *ᵥ (fun j => dyad p j) = trueVector h v p := by
    rw [trueNormalTensor,←Matrix.mulVec_mulVec,Matrix.neg_mulVec,←Matrix.mulVec_mulVec,
      tensor_on_line,Matrix.mulVec_neg]
    rfl
  change projected _ _ _ (differences ((frame*trueNormalTensor h v)*ᵥ(fun j => dyad p j))) n t = _
  rw [e,curvatureAt,true_normal_action]
  rfl

/-- Both exact side inputs lie inside the original root tubes; the center is physically flat.
The Euclidean four-direction is otherwise arbitrary on the unit sphere. -/
theorem unit_gap (h v : Space)
    (hh : h ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) vertical.ε)
    (physical : ∀ i k, ‖actualH h v i k‖=1) (p : Parameters) (unit : ‖p‖=1) :
    ‖lineJet h v p 3 0 - candidate p‖ ≤ 143/1000 := by
  have L : length (fun j => p j) = 1 := by
    change Real.sqrt (∑ j,(p j)^2)=1
    rw [←EuclideanSpace.real_norm_sq_eq,Real.sqrt_sq (norm_nonneg _),unit]
  rw [lineJet_physical,third_formula,candidate]
  apply perturbation
  · exact physical_inverse_norm h v hh hv
  · exact physical_inverse_gap h v hh hv
  · intro i k
    simp [weightAt,physical]
  · intro i k
    exact midpoint_weight_error h v hh hv physical _ _ k
  · rw [directionAt,along,phaseOf_length]
    have q := actual_tangent_operator h v hh hv (fun j => p j)
    rw [L,mul_one] at q
    exact q.trans (by norm_num)
  · rw [candidateDirection,along,phaseOf_length]
    have q : length (proposalFrame *ᵥ (fun j => p j)) ≤
        (1000001/10^6:ℝ)*length (fun j => p j) := proposal_operator (fun j => p j)
    rw [L,mul_one] at q
    exact q.trans (by norm_num)
  · simpa only [curvatureAt,unit,one_pow,mul_one] using true_source_quadratic_direction h v hh hv p
  · have q := physical_proposal_bound p
    rw [unit,one_pow,mul_one] at q
    exact q.trans (by norm_num)
  · have e : directionAt h v p - candidateDirection p =
        phaseOf ((tangent (actualH h v) - proposalFrame)*ᵥ(fun j => p j)) := by
      rw [Matrix.sub_mulVec]
      rfl
    rw [e,phaseOf_length]
    have q := (frame_directions (tangent (actualH h v)-proposalFrame) (fun j => p j)).trans
      (mul_le_mul_of_nonneg_right (true_tangent_proposal_error h v hh hv) (length_nonneg _))
    rw [L,mul_one] at q
    exact q.trans (by norm_num)
  · rw [map_sub]
    have q := true_source_discrepancy h v hh hv p
    rw [unit,one_pow,mul_one] at q
    exact q.trans (by norm_num [FirstHessian.quadraticError])

#print axioms unit_gap
open Lean in
run_cmd do
  for n in #[``lineJet_physical,``unit_gap] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "{n} uses {ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.FirstCubic
