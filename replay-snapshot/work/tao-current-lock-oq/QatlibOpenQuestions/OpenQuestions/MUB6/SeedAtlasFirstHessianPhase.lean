module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstHessianBound
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasHessianTensorTransport
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

/-!
# The physical norm of the first released quadratic proposal and its remaining perturbation
oq_supports: mub6
-/

@[expose] public section
set_option warningAsError true
set_option autoImplicit false
open Metric
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian
open HessianTensorTransport MatchedPhaseError SourceChartCoordinates PhysicalNormalMap

/-- The actual 36-entry quadratic phase proposal obeys the paper's 1.313 budget on every real direction. -/
theorem physical_proposal_bound (p : Parameters) :
    ‖flatten (quadratic (quadraticColumn (coefficients proposal)) p)‖ ≤ (1313/1000:ℝ)*‖p‖^2 := by
  apply (norm_of_spectral proposal (13129/10000) operator_bound p).trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  norm_num [NormalBasis.frameBound]

def quadraticError : ℚ := (1+1/10^10)*(8/5)*(201/10^6+(7/2)*(1/4000)*(4+1/4000))

/-- A bound for the true-to-proposal discrepancy suffices for exactly the quadratic
hypothesis of the first published closed-ball enclosure. -/
theorem true_quadratic_on_ball (trueCoefficients : QuadraticNormal) (p : Parameters)
    (hp : p ∈ closedBall 0 (WholeBall.Seed0.calibrated.r:ℝ))
    (gap : ‖flatten (quadratic (quadraticColumn trueCoefficients) p) -
      flatten (quadratic (quadraticColumn (coefficients proposal)) p)‖ ≤ (quadraticError:ℝ)*‖p‖^2) :
    ‖flatten (quadratic (quadraticColumn trueCoefficients) p)‖ ≤
      (WholeBall.Seed0.calibrated.beta:ℝ)*(WholeBall.Seed0.calibrated.r:ℝ)^2 := by
  let a := flatten (quadratic (quadraticColumn trueCoefficients) p)
  let b := flatten (quadratic (quadraticColumn (coefficients proposal)) p)
  have e : ‖a‖ ≤ ‖a-b‖+‖b‖ := by simpa only [sub_add_cancel] using norm_add_le (a-b) b
  have c : (quadraticError:ℝ)+1313/1000 ≤ (WholeBall.Seed0.calibrated.beta:ℝ) := by
    norm_num [quadraticError,WholeBall.Seed0.calibrated]
  have hnorm : ‖p‖ ≤ (WholeBall.Seed0.calibrated.r:ℝ) := by simpa only [mem_closedBall,dist_zero_right] using hp
  calc
    _ ≤ ‖a-b‖+‖b‖ := e
    _ ≤ (quadraticError:ℝ)*‖p‖^2 + (1313/1000:ℝ)*‖p‖^2 := add_le_add gap (physical_proposal_bound p)
    _ ≤ (WholeBall.Seed0.calibrated.beta:ℝ)*‖p‖^2 := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right c (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (by norm_num [WholeBall.Seed0.calibrated])

#print axioms physical_proposal_bound
run_cmd do
  for n in [``physical_proposal_bound,``true_quadratic_on_ball] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian
