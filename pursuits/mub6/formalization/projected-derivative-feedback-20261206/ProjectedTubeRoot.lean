import MUB6Joint.Mixed.ProjectedDerivativeFeedback
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.ProjectedDerivativeFeedback

/-- A known normal tube already bounds the distance from zero to the same
root. Use an independent projected derivative along that segment, without
multiplying the full normal residual by the readout norm. -/
theorem projected_from_zero_tube {N V : Type*} [NormedAddCommGroup N]
    [NormedSpace ℝ N] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (C : N →L[ℝ] V) (F : N → N) (F' : N → N →L[ℝ] N)
    {s : Set N} {z : N} {k d τ : ℝ}
    (hs : Convex ℝ s) (hzero : 0 ∈ s) (hz : z ∈ s)
    (hF : ∀ x ∈ s, HasFDerivWithinAt F (F' x) s x)
    (outputDerivative : ∀ x ∈ s,
      ‖C.comp (ContinuousLinearMap.id ℝ N - F' x)‖ ≤ k)
    (root : F z = 0) (hk : 0 ≤ k)
    (rootNorm : ‖z‖ ≤ τ) (residual : ‖C (F 0)‖ ≤ d) :
    ‖C z‖ ≤ d + k*τ := by
  let G := fun y => C (y-F y)
  have hG : ∀ x∈s, HasFDerivWithinAt G
      (C.comp (ContinuousLinearMap.id ℝ N - F' x)) s x := by
    intro x hx
    have h : HasFDerivWithinAt (fun y => y-F y)
        (ContinuousLinearMap.id ℝ N - F' x) s x :=
      (hasFDerivWithinAt_id x s).sub (hF x hx)
    simpa only [G, Function.comp_def] using C.hasFDerivAt.comp_hasFDerivWithinAt x h
  have step := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le hG outputDerivative hzero hz
  have rep : G z - G 0 = C z + C (F 0) := by
    simp [G,root,sub_neg_eq_add]
  have tr : ‖C z‖ ≤ ‖G z-G 0‖+‖C (F 0)‖ := by
    calc
      ‖C z‖ = ‖(G z-G 0)-C (F 0)‖ := by rw [rep,add_sub_cancel_right]
      _ ≤ _ := norm_sub_le _ _
  have st := step.trans (mul_le_mul_of_nonneg_left (by simpa only [sub_zero] using rootNorm) hk)
  linarith only [tr,st,residual]

#print axioms projected_from_zero_tube
run_cmd do
  for ax in ← Lean.collectAxioms ``projected_from_zero_tube do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.ProjectedDerivativeFeedback
