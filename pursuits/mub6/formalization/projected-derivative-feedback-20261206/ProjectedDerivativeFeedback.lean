import MUB6Joint.Mixed.ProjectedTrialFeedback
import Mathlib.Analysis.Calculus.MeanValue
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.ProjectedDerivativeFeedback

/-- Scratch candidate, not kernel-checked here.  The convex set `s` contains the
whole closed segment from the trial `a` to the root `z`.  `F' x` is a derivative
within `s`; this is the part of a C¹ hypothesis needed by the mean-value theorem
(no additional continuity assumption on `F'` is needed for these two bounds). -/
theorem projected_of_derivative_bounds {N V : Type*} [NormedAddCommGroup N]
    [NormedSpace ℝ N] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (C : N →L[ℝ] V) (F : N → N) (F' : N → N →L[ℝ] N)
    {s : Set N} {z a : N} {q k e d c : ℝ}
    (hs : Convex ℝ s) (ha : a ∈ s) (hz : z ∈ s)
    (hF : ∀ x ∈ s, HasFDerivWithinAt F (F' x) s x)
    (normalDerivative : ∀ x ∈ s,
      ‖ContinuousLinearMap.id ℝ N - F' x‖ ≤ q)
    (outputDerivative : ∀ x ∈ s,
      ‖C.comp (ContinuousLinearMap.id ℝ N - F' x)‖ ≤ k)
    (root : F z = 0) (hsmall : q < 1) (hk : 0 ≤ k)
    (normalResidual : ‖F a‖ ≤ e) (outputResidual : ‖C (F a)‖ ≤ d)
    (trial : ‖C a‖ ≤ c) :
    ‖C z‖ ≤ c + d + k * (e / (1 - q)) := by
  have hG : ∀ x ∈ s, HasFDerivWithinAt (fun y => y - F y)
      (ContinuousLinearMap.id ℝ N - F' x) s x := by
    intro x hx
    exact (hasFDerivWithinAt_id x s).sub (hF x hx)
  have hCG : ∀ x ∈ s, HasFDerivWithinAt (fun y => C (y - F y))
      (C.comp (ContinuousLinearMap.id ℝ N - F' x)) s x := by
    intro x hx
    simpa only [Function.comp_def] using
      C.hasFDerivAt.comp_hasFDerivWithinAt x (hG x hx)
  have normalStep : ‖(z - F z) - (a - F a)‖ ≤ q * ‖z - a‖ :=
    hs.norm_image_sub_le_of_norm_hasFDerivWithin_le
      hG normalDerivative ha hz
  have outputStep : ‖C ((z - F z) - (a - F a))‖ ≤ k * ‖z - a‖ := by
    rw [map_sub]
    exact hs.norm_image_sub_le_of_norm_hasFDerivWithin_le
      hCG outputDerivative ha hz
  exact MUB6Joint.ProjectedTrialFeedback.projected C F root hsmall hk
    normalResidual outputResidual trial normalStep outputStep

#print axioms projected_of_derivative_bounds
run_cmd do
  for ax in ← Lean.collectAxioms ``projected_of_derivative_bounds do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end MUB6Joint.ProjectedDerivativeFeedback
