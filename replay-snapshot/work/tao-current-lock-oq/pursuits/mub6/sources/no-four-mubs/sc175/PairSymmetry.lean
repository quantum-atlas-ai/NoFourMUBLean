import NoFourMUBs.StageC.Interface
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace NoFourMUBs.StageC.OrderedPairs
open Hadamard6

/-- Swapping the two actual perturbed labels conjugates their complex phase sum. -/
theorem star_swap (a b x y : I6 → ℝ) :
    star (Se' a b (fun j => x j - y j)) = Se' b a (fun j => y j - x j) := by
  simp only [Se', Qe, star_sum, star_mul', star_e, neg_sub]

/-- Physical orthogonality exclusion is symmetric in its two labelled neighborhoods. -/
theorem orth_swap {P δ : RMat6} {a b : I6 → ℝ} {s t : ℝ}
    (h : EdgeOExcl P δ a s b t) : EdgeOExcl P δ b t a s := by
  intro y x hy0 hy hx0 hx cy cx zero
  apply h x y hx0 hx hy0 hy cx cy
  rw [← star_swap b a y x, zero, star_zero]

/-- Physical unbiasedness exclusion is symmetric in its two labelled neighborhoods. -/
theorem cross_swap {P δ : RMat6} {a b : I6 → ℝ} {s t : ℝ}
    (h : EdgeUExcl P δ a s b t) : EdgeUExcl P δ b t a s := by
  intro y x hy0 hy hx0 hx cy cx six
  apply h x y hx0 hx hy0 hy cx cy
  rw [← star_swap b a y x, norm_star, six]

/-- Ascending pairs suffice for both directed Stage C fields when surviving bits hold in both directions. -/
theorem directions {α : Type*} [LinearOrder α] {P δ : RMat6} {v : α → I6 → ℝ} {s : α → ℝ}
    {O U : α → α → Prop}
    (upper : ∀ b d, b ≤ d →
      ((O b d ∧ O d b) ∨ EdgeOExcl P δ (v b) (s b) (v d) (s d)) ∧
      ((U b d ∧ U d b) ∨ EdgeUExcl P δ (v b) (s b) (v d) (s d))) (b d : α) :
    (O b d ∨ EdgeOExcl P δ (v b) (s b) (v d) (s d)) ∧
    (U b d ∨ EdgeUExcl P δ (v b) (s b) (v d) (s d)) := by
  rcases le_total b d with h | h
  · obtain ⟨o, u⟩ := upper b d h
    exact ⟨o.imp And.left id, u.imp And.left id⟩
  · obtain ⟨o, u⟩ := upper d b h
    exact ⟨o.imp And.right orth_swap, u.imp And.right cross_swap⟩

#print axioms directions
run_cmd do
  for ax in ← Lean.collectAxioms ``directions do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end NoFourMUBs.StageC.OrderedPairs
