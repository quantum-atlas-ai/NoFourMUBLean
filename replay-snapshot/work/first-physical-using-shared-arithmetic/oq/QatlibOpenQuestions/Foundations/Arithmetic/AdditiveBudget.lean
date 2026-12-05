module

public import Init.Data.Nat.Basic
import Lean.Elab.Tactic.Omega

/-! Accumulation of uniform step costs on natural numbers. -/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibOpenQuestions.Foundations.Arithmetic.AdditiveBudget

@[expose] public section

/-- If each step increases a natural-valued sequence by at most price,
its total increase is at most queryCount * price. -/
theorem le_initial_add_mul_of_le_succ (prob : Nat → Nat) (price : Nat)
    (perturbation : ∀ k, prob (k + 1) ≤ prob k + price) (queryCount : Nat) :
    prob queryCount ≤ prob 0 + queryCount * price := by
  induction queryCount with
  | zero => simp
  | succ n ih =>
    have next := perturbation n
    rw [Nat.succ_mul]
    omega

end
end QatlibOpenQuestions.Foundations.Arithmetic.AdditiveBudget
