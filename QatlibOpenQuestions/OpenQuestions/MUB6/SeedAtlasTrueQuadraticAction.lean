module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPhysicalHessianVariation
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstHessianPhase
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasTrueTangentSize
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# True normal curvature along a real parameter direction at a physical first-seed center
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Metric Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian
open QatlibOpenQuestions.MUB6.SeedSide
open Center.Seed0
open NormalBasis (Cell frame frameBound frame_operator_bound)
open NormalGram (K N)
open NormalGram.Seed0 (length energy length_add length_nonneg canonicalLeft)
open StoredJacobian (P)
open FirstTangent (tangent proposalFrame jac jac_frame)
open ExactCenterGram (normalJac pack exact_center_gram physical_inverse_norm)
open PhysicalNormalMap (Parameters)
open GramVariation (Phase bilinear)
open ForcedCompletion.Seed0 (actualH)
open HessianTensorTransport (dyad)
open MatchedPhaseError (flatten)

def phaseOf (x : Cell → ℝ) : Phase := fun i k => x (i,k)
def along (a : Matrix Cell (Fin 4) ℝ) (p : Parameters) : Phase := phaseOf (a *ᵥ (fun j => p j))

theorem phaseOf_length (x : Cell → ℝ) : ‖flatten (phaseOf x)‖ = length x := by
  change ‖flatten (phaseOf x)‖ = Real.sqrt (∑ j, (flatten (phaseOf x) j)^2)
  rw [← EuclideanSpace.real_norm_sq_eq (flatten (phaseOf x)),Real.sqrt_sq (norm_nonneg _)]

private theorem parameter_length (p : Parameters) : length (fun j => p j) = ‖p‖ := by
  change Real.sqrt (∑ j, (p j)^2) = ‖p‖
  rw [← EuclideanSpace.real_norm_sq_eq,Real.sqrt_sq (norm_nonneg _)]

noncomputable def secondAlong (h v : Space) (a : Matrix Cell (Fin 4) ℝ) (p : Parameters) : K → ℝ :=
  pack (bilinear (HessianWeights.physical h v) (along a p) (along a p))

/-- With the true center operator and the measured source tangent, the bilinear variation bound
holds on every direction, with no operator or tangent-approximation assumptions. -/
theorem actual_second_variation (h v : Space)
    (hh : h ∈ closedBall (rationalPoint horizontalCenter) Center.Seed0.horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) Center.Seed0.vertical.ε) (p : Parameters) :
    length (secondAlong h v (tangent (actualH h v)) p - secondAlong h v proposalFrame p) ≤
      (7/2:ℝ)*(1/4000)*(4+1/4000)*‖p‖^2 := by
  let t := tangent (actualH h v)
  have diff : along t p-along proposalFrame p = phaseOf ((t-proposalFrame)*ᵥ(fun j => p j)) := by
    rw [Matrix.sub_mulVec]
    rfl
  have a : ‖flatten (along t p-along proposalFrame p)‖ ≤ (1/4000:ℝ)*‖p‖ := by
    rw [diff,phaseOf_length]
    apply (FirstTangent.frame_directions _ _).trans
    rw [parameter_length]
    have g : FirstTangent.magnitude (t-proposalFrame) ≤ 1/4000 :=
      (FirstTangent.true_tangent_proposal_error h v hh hv).trans (by norm_num)
    exact mul_le_mul_of_nonneg_right g (norm_nonneg _)
  have b : ‖flatten (along proposalFrame p)‖ ≤ 2*‖p‖ := by
    rw [along,phaseOf_length]
    apply (FirstTangent.frame_directions _ _).trans
    rw [parameter_length]
    exact mul_le_mul_of_nonneg_right FirstTangent.proposal_frobenius (norm_nonneg _)
  exact HessianWeights.calibrated_quadratic_difference h v hh hv _ _ ‖p‖ (norm_nonneg _) a b

noncomputable def proposedNormal (p : Parameters) : N → ℝ := proposal *ᵥ fun j => dyad p j
noncomputable def proposedVector (p : Parameters) : Cell → ℝ := frame *ᵥ proposedNormal p

noncomputable def trueVector (h v : Space) (p : Parameters) : Cell → ℝ :=
  -(frame *ᵥ (canonicalLeft (normalJac (actualH h v)) *ᵥ secondAlong h v (tangent (actualH h v)) p))

noncomputable def candidateResidual (h v : Space) (p : Parameters) : K → ℝ :=
  jac (actualH h v) *ᵥ proposedVector p + secondAlong h v proposalFrame p

/-- This is the same signed direct Gram derivative, with the inverse of the same normal Jacobian. -/
theorem true_vector_error (h v : Space)
    (hh : h ∈ closedBall (rationalPoint horizontalCenter) Center.Seed0.horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) Center.Seed0.vertical.ε) (p : Parameters)
    (res : length (candidateResidual h v p) ≤ (201/10^6:ℝ)*‖p‖^2) :
    length (trueVector h v p-proposedVector p) ≤ (quadraticError:ℝ)*‖p‖^2 := by
  let W := canonicalLeft (normalJac (actualH h v))
  let J := jac (actualH h v)
  let delta := secondAlong h v (tangent (actualH h v)) p - secondAlong h v proposalFrame p
  have wx : W*(J*frame) = 1 := by rw [show J*frame=normalJac (actualH h v) from jac_frame _]; exact (exact_center_gram h v hh hv).2.2
  have wz : W *ᵥ (J *ᵥ (frame *ᵥ proposedNormal p)) = proposedNormal p := by
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc W J frame,wx,Matrix.one_mulVec]
  have correction : trueVector h v p-proposedVector p = -(frame *ᵥ (W *ᵥ (candidateResidual h v p+delta))) := by
    have q : candidateResidual h v p+delta = J*ᵥ(frame*ᵥproposedNormal p) + secondAlong h v (tangent (actualH h v)) p := by
      dsimp only [candidateResidual,proposedVector,delta,J]
      abel
    rw [q,Matrix.mulVec_add,wz,Matrix.mulVec_add]
    change -(frame *ᵥ (W *ᵥ _)) - frame *ᵥ proposedNormal p = _
    abel
  have neg (y : Cell → ℝ) : length (-y)=length y := by simp [length,energy]
  have r : length (candidateResidual h v p+delta) ≤
      ((201/10^6:ℝ)+(7/2)*(1/4000)*(4+1/4000))*‖p‖^2 := by
    apply (length_add _ _).trans
    rw [add_mul]
    exact add_le_add res (actual_second_variation h v hh hv p)
  have x0 : 0 ≤ (frameBound:ℝ) := by norm_num [frameBound]
  rw [correction,neg]
  apply (frame_operator_bound _).trans
  calc
    _ ≤ (frameBound:ℝ)*((8/5:ℝ)*length (candidateResidual h v p+delta)) :=
      mul_le_mul_of_nonneg_left (physical_inverse_norm h v hh hv _) x0
    _ ≤ (frameBound:ℝ)*((8/5:ℝ)*(((201/10^6:ℝ)+(7/2)*(1/4000)*(4+1/4000))*‖p‖^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left r (by norm_num)) x0
    _ = _ := by norm_num [quadraticError,frameBound]; ring

#print axioms true_vector_error
run_cmd do
  for ax in ← Lean.collectAxioms ``true_vector_error do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "{ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian
