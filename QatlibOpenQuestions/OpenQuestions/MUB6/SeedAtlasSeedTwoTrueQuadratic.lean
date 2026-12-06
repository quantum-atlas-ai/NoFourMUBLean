module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoQuadraticResidual
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoGaugeBudget
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasHessianTensorTransport
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix Metric
namespace QatlibOpenQuestions.MUB6.SeedAtlas.WholeBall.Seed2

/-- Larger independently checkable quadratic allowance; exact release radius
and final budget remain unchanged. Other derivative inequalities remain explicit. -/
def quadraticBudget : Bounds := { gaugeBudget with beta := 651/500 }

theorem quadratic_budget_passes : quadraticBudget.passes = true := by decide +kernel

end QatlibOpenQuestions.MUB6.SeedAtlas.WholeBall.Seed2

namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed2
open QatlibOpenQuestions.MUB6.SeedSide
open Center Trig.Record0002
open NormalBasis (Cell frame frameBound normalCombination normalColumn)
open NormalGram (K N)
open NormalGram.Seed0 (length length_add length_nonneg canonicalLeft)
open StoredJacobian (P rows)
open ExactCenterGram (normalJac pack)
open ExactCenterGram.Seed2 (physical_left physical_inverse_norm)
open ForcedCompletion.Seed2 (actualH all_entries)
open FirstTangent (jac jac_frame frame_directions)
open FirstTangent.Seed2 (tangent proposalFrame true_tangent_proposal_error)
open PhysicalNormalMap (Parameters)
open GramVariation (Phase bilinear)
open MatchedPhaseError (flatten quadratic)
open HessianTensorTransport (dyad coefficients)
open SourceChartCoordinates (quadraticColumn)
open CenterPhaseLift.Seed2 (actual_phase_close_fine)

private theorem parameter_length (p : Parameters) : length (fun j => p j) = ‖p‖ := by
  change Real.sqrt (∑ j, (p j)^2) = ‖p‖
  rw [← EuclideanSpace.real_norm_sq_eq,Real.sqrt_sq (norm_nonneg _)]

private theorem dyad_length (p : Parameters) : length (fun j => dyad p j) = ‖p‖^2 := by
  change Real.sqrt (∑ j, (dyad p j)^2) = _
  rw [← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg _),HessianTensorTransport.dyad_norm]

private theorem norm_entry (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) (i j : Fin 6) :
    ‖actualH h v i j‖ ≤ 1+1/8192 := by
  let u := CenterPhaseLift.unitPhase (CenterPhaseLift.dephase StoredJacobian.Seed2.stored i j:ℚ)
  have d : ‖actualH h v i j-u‖ ≤ 1/130000 := actual_phase_close_fine _ _ hh hv _ _
  have t := norm_add_le (actualH h v i j-u) u
  rw [sub_add_cancel] at t
  have one : ‖u‖=1 := by simp [u,CenterPhaseLift.unitPhase,Complex.norm_exp]
  linarith only [d,t,one]

private theorem norm_weights (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) (p : P) (k : Fin 6) :
    ‖physicalWeights (actualH h v) p k‖ ≤ 1001/1000 := by
  rw [physicalWeights,norm_mul,norm_neg,norm_star]
  apply (mul_le_mul (norm_entry h v hh hv _ _) (norm_entry h v hh hv _ _) (norm_nonneg _) (by norm_num)).trans
  norm_num

noncomputable def secondAlong (h v : Space) (a : Matrix Cell (Fin 4) ℝ) (p : Parameters) : K → ℝ :=
  pack (bilinear (physicalWeights (actualH h v)) (along a p) (along a p))

/-- Variation between the actual and proposed first-order predictor, with the
actual Seed2 center and its true inverse already instantiated. -/
theorem actual_second_variation (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) (p : Parameters) :
    length (secondAlong h v (tangent (actualH h v)) p-secondAlong h v proposalFrame p) ≤
      (7/2:ℝ)*(1/4000)*(4002/1000+1/4000)*‖p‖^2 := by
  let t := tangent (actualH h v)
  have diff : along t p-along proposalFrame p = phaseOf ((t-proposalFrame)*ᵥ(fun j => p j)) := by
    rw [Matrix.sub_mulVec]
    rfl
  have a : ‖flatten (along t p-along proposalFrame p)‖ ≤ (1/4000:ℝ)*‖p‖ := by
    rw [diff,phaseOf_length]
    apply (frame_directions _ _).trans
    rw [parameter_length]
    have g : FirstTangent.magnitude (t-proposalFrame) ≤ 1/4000 :=
      (true_tangent_proposal_error h v hh hv).trans (by norm_num)
    exact mul_le_mul_of_nonneg_right g (norm_nonneg _)
  have b : ‖flatten (along proposalFrame p)‖ ≤ (2001/1000:ℝ)*‖p‖ := by
    rw [along,phaseOf_length]
    apply (frame_directions _ _).trans
    rw [parameter_length]
    exact mul_le_mul_of_nonneg_right proposal_frob (norm_nonneg _)
  exact GenericQuadratic.calibrated_quadratic_difference _ (norm_weights h v hh hv) _ _ ‖p‖ (norm_nonneg _) a b

noncomputable def proposedNormal (p : Parameters) : N → ℝ := proposal*ᵥ(fun j => dyad p j)
noncomputable def proposedVector (p : Parameters) : Cell → ℝ := frame*ᵥproposedNormal p
noncomputable def trueVector (h v : Space) (p : Parameters) : Cell → ℝ :=
  -(frame*ᵥ(canonicalLeft (normalJac (actualH h v))*ᵥsecondAlong h v (tangent (actualH h v)) p))

noncomputable def candidateResidual (h v : Space) (p : Parameters) : K → ℝ :=
  jac (actualH h v)*ᵥproposedVector p+secondAlong h v proposalFrame p

theorem source_residual_action (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) (p : Parameters) :
    length (candidateResidual h v p) ≤ (205/10^6:ℝ)*‖p‖^2 := by
  let M := physicalResidual (actualH h v)
  have eq : M*ᵥ(fun j => dyad p j) = candidateResidual h v p := by
    rw [show M = _ from tensor_residual_identity (actualH h v),Matrix.add_mulVec,tensor_on_line]
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    exact add_comm _ _
  rw [← eq]
  apply (GenericQuadratic.matrix_directions M _).trans
  rw [dyad_length]
  exact mul_le_mul_of_nonneg_right (physical_residual_frob _ (all_entries h v hh hv)) (sq_nonneg _)

def quadraticError : ℚ := (1+1/10^10)*(7/4)*(205/10^6+(7/2)*(1/4000)*(4002/1000+1/4000))

theorem true_vector_error (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) (p : Parameters) :
    length (trueVector h v p-proposedVector p) ≤ (quadraticError:ℝ)*‖p‖^2 := by
  let H := actualH h v
  let W := canonicalLeft (normalJac H)
  have wx : W*(jac H*frame)=1 := by rw [jac_frame]; exact physical_left h v hh hv
  have b := GenericQuadratic.generic_correction_bound (jac H) W (proposedNormal p)
    (secondAlong h v (tangent H) p) (secondAlong h v proposalFrame p) wx
    (c:=7/4) (by norm_num) (physical_inverse_norm h v hh hv)
    (source_residual_action h v hh hv p) (actual_second_variation h v hh hv p)
  change length (trueVector h v p-proposedVector p) ≤ _ at b
  apply b.trans
  norm_num [quadraticError,frameBound]
  apply le_of_eq
  ring

noncomputable def trueNormalTensor (h v : Space) : HessianTensorTransport.Coeffs :=
  -(canonicalLeft (normalJac (actualH h v))*secondTensor (physicalWeights (actualH h v))
    (tangent (actualH h v)) (tangent (actualH h v)))

private theorem image_normal (z : Fin 21 → ℝ) : normalCombination z = phaseOf (frame*ᵥz) := by
  ext i k
  simp only [phaseOf,normalCombination,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mulVec,dotProduct,frame]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

theorem true_normal_action (h v : Space) (p : Parameters) :
    quadratic (quadraticColumn (coefficients (trueNormalTensor h v))) p = phaseOf (trueVector h v p) := by
  rw [HessianTensorTransport.action,image_normal,trueNormalTensor,Matrix.neg_mulVec,
    ← Matrix.mulVec_mulVec,tensor_on_line,Matrix.mulVec_neg]
  rfl

theorem true_source_hessian (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) (p : Parameters)
    (hp : p∈closedBall 0 (WholeBall.Seed2.quadraticBudget.r:ℝ)) :
    ‖flatten (quadratic (quadraticColumn (coefficients (trueNormalTensor h v))) p)‖ ≤
      (WholeBall.Seed2.quadraticBudget.beta:ℝ)*(WholeBall.Seed2.quadraticBudget.r:ℝ)^2 := by
  let a := flatten (quadratic (quadraticColumn (coefficients (trueNormalTensor h v))) p)
  let b := flatten (quadratic (quadraticColumn (coefficients proposal)) p)
  have diff : a-b = flatten (phaseOf (trueVector h v p-proposedVector p)) := by
    have aeq : a = flatten (phaseOf (trueVector h v p)) := by
      dsimp only [a]
      rw [true_normal_action]
    have beq : b = flatten (phaseOf (proposedVector p)) := by
      dsimp only [b]
      rw [HessianTensorTransport.action,image_normal]
      rfl
    rw [aeq,beq,←map_sub]
    rfl
  have gap : ‖a-b‖ ≤ (quadraticError:ℝ)*‖p‖^2 := by
    rw [diff,phaseOf_length]
    exact true_vector_error h v hh hv p
  have propose : ‖b‖ ≤ (frameBound:ℝ)*(259/200:ℝ)*‖p‖^2 :=
    HessianTensorTransport.norm_of_spectral proposal _ proposal_op p
  have tri : ‖a‖ ≤ ‖a-b‖+‖b‖ := by simpa only [sub_add_cancel] using norm_add_le (a-b) b
  have c : (quadraticError:ℝ)+(frameBound:ℝ)*(259/200:ℝ) ≤ (WholeBall.Seed2.quadraticBudget.beta:ℝ) := by
    norm_num [quadraticError,frameBound,WholeBall.Seed2.quadraticBudget]
  have pr : ‖p‖ ≤ (WholeBall.Seed2.quadraticBudget.r:ℝ) := by
    simpa only [mem_closedBall,dist_zero_right] using hp
  calc
    ‖a‖ ≤ ‖a-b‖+‖b‖ := tri
    _ ≤ (quadraticError:ℝ)*‖p‖^2+(frameBound:ℝ)*(259/200:ℝ)*‖p‖^2 := add_le_add gap propose
    _ ≤ (WholeBall.Seed2.quadraticBudget.beta:ℝ)*‖p‖^2 := by
      rw [←add_mul]
      exact mul_le_mul_of_nonneg_right c (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) pr 2) (by norm_num [WholeBall.Seed2.quadraticBudget])

#print axioms true_source_hessian
run_cmd do
  for decl in [``WholeBall.Seed2.quadratic_budget_passes,``true_source_hessian,``true_normal_action] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed2
