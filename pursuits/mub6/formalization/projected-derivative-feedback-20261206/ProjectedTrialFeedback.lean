import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

set_option autoImplicit false
namespace MUB6Joint.ProjectedTrialFeedback

/-- A Lipschitz bound on the Picard map in the four output coordinates is sharper
    than applying the norm of C to a global normal-coordinate estimate. -/
theorem projected {N V : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (C : N →L[ℝ] V) (F : N → N) {z a : N} {q k e d c : ℝ}
    (root : F z = 0) (hsmall : q < 1) (hk : 0 ≤ k)
    (normalResidual : ‖F a‖ ≤ e) (outputResidual : ‖C (F a)‖ ≤ d) (trial : ‖C a‖ ≤ c)
    (normalStep : ‖(z-F z)-(a-F a)‖ ≤ q*‖z-a‖)
    (outputStep : ‖C ((z-F z)-(a-F a))‖ ≤ k*‖z-a‖) :
    ‖C z‖ ≤ c+d+k*(e/(1-q)) := by
  let step := (z-F z)-(a-F a)
  have split : z-a = step-F a := by dsimp [step]; rw [root]; abel
  have tri : ‖z-a‖ ≤ ‖step‖+‖F a‖ :=
    calc
      ‖z-a‖ = ‖step-F a‖ := congrArg norm split
      _ ≤ _ := norm_sub_le _ _
  have dn : ‖z-a‖ ≤ e/(1-q) := by
    apply (le_div_iff₀ (by linarith : 0 < 1-q)).mpr
    change ‖step‖ ≤ q * ‖z-a‖ at normalStep
    linarith only [tri, normalStep, normalResidual]
  have rep : z = a+(step-F a) := by rw [← split]; abel
  have proj : C z = C a+(C step-C (F a)) := by
    calc
      C z = C (a+(step-F a)) := congrArg C rep
      _ = _ := by rw [map_add,map_sub]
  have tr : ‖C z‖ ≤ ‖C a‖ + (‖C step‖ + ‖C (F a)‖) := by
    rw [proj]
    calc
      _ ≤ ‖C a‖ + ‖C step - C (F a)‖ := norm_add_le _ _
      _ ≤ _ := by linarith only [norm_sub_le (C step) (C (F a))]
  change ‖C step‖ ≤ k * ‖z-a‖ at outputStep
  have pu := outputStep.trans (mul_le_mul_of_nonneg_left dn hk)
  linarith only [tr, trial, outputResidual, pu]

end MUB6Joint.ProjectedTrialFeedback
