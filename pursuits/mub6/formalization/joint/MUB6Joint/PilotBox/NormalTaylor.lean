import MUB6Joint.PilotBox.JacobianTaylor

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.NormalTaylor
open Set

/-- Varying the normal coordinate changes the normal derivative by its first-order
bound and a uniform second-order remainder. -/
theorem increment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g h : ℝ → E) (r a b : ℝ)
    (df : ∀ t ∈ Icc 0 r, HasDerivAt f (g t) t)
    (dg : ∀ t ∈ Icc 0 r, HasDerivAt g (h t) t)
    (g0 : ‖g 0‖ ≤ a) (hBound : ∀ t ∈ Icc 0 r, ‖h t‖ ≤ b)
    (t : ℝ) (ht : t ∈ Icc 0 r) :
    ‖f t - f 0‖ ≤ a*t + b*t^2/2 := by
  have lin (s : ℝ) : HasDerivAt (fun x : ℝ => a+b*x) b s := by
    simpa [id_eq] using (((hasDerivAt_id s).const_mul b).const_add a)
  have quad (s : ℝ) : HasDerivAt (fun x : ℝ => a*x+b*x^2/2) (a+b*s) s := by
    have id := hasDerivAt_id s
    convert (id.const_mul a).add (((id.pow 2).const_mul b).div_const 2) using 1
    · rfl
    · norm_num [id_eq]
      ring
  have linBound : ∀ s ∈ Icc 0 r, ‖g s‖ ≤ a+b*s := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (fun s hs => (dg s hs).continuousAt.continuousWithinAt)
      (fun s hs => (dg s ⟨hs.1,hs.2.le⟩).hasDerivWithinAt)
      (by simpa using g0) ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn)
      (fun s _ => (lin s).hasDerivWithinAt) (fun s hs => hBound s ⟨hs.1,hs.2.le⟩)
  have result : ∀ s ∈ Icc 0 r, ‖f s - f 0‖ ≤ a*s+b*s^2/2 := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (fun s hs => ((df s hs).sub_const (f 0)).continuousAt.continuousWithinAt)
      (fun s hs => ((df s ⟨hs.1,hs.2.le⟩).sub_const (f 0)).hasDerivWithinAt)
      (by simp) (((continuous_const.mul continuous_id).add
        (((continuous_const.mul (continuous_id.pow 2)).div_const 2))).continuousOn)
      (fun s _ => (quad s).hasDerivWithinAt) (fun s hs => linBound s ⟨hs.1,hs.2.le⟩)
  exact result t ht

#print axioms increment
run_cmd do
  for ax in ← Lean.collectAxioms ``increment do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.NormalTaylor
