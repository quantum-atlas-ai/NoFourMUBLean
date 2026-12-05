import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPredictorRemainder
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.JacobianTaylor
open Polynomial Set

private noncomputable def majorant (a b c d : ℝ) : Fin 4 → ℝ[X] := ![
  C a + C b*X + C (c/2)*X^2 + C (d/6)*X^3,
  C b + C c*X + C (d/2)*X^2,
  C c + C d*X,
  C d]

private theorem derivative_majorant (a b c d t : ℝ) (i : Fin 3) :
    ((majorant a b c d i.castSucc).derivative).eval t =
      (majorant a b c d i.succ).eval t := by
  fin_cases i <;> simp [majorant, Polynomial.derivative_mul, Polynomial.derivative_pow] <;> ring

/-- A third derivative bound controls variation along a closed parameter ray. -/
theorem ray_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Fin 4 → ℝ → E) (r a b c d : ℝ)
    (deriv : ∀ (i : Fin 3) t, t ∈ Icc 0 r → HasDerivAt (f i.castSucc) (f i.succ t) t)
    (h0 : ‖f 0 0‖ ≤ a) (h1 : ‖f 1 0‖ ≤ b) (h2 : ‖f 2 0‖ ≤ c)
    (h3 : ∀ t ∈ Icc 0 r, ‖f 3 t‖ ≤ d) (t : ℝ) (ht : t ∈ Icc 0 r) :
    ‖f 0 t‖ ≤ a + b*t + c*t^2/2 + d*t^3/6 := by
  let bound (i : Fin 4) (s : ℝ) := (majorant a b c d i).eval s
  have atzero (i : Fin 3) : ‖f i.castSucc 0‖ ≤ bound i.castSucc 0 := by
    fin_cases i <;> simp [bound,majorant,h0,h1,h2]
  have step (i : Fin 3) (higher : ∀ s ∈ Icc 0 r, ‖f i.succ s‖ ≤ bound i.succ s) :
      ∀ s ∈ Icc 0 r, ‖f i.castSucc s‖ ≤ bound i.castSucc s := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (fun s hs => (deriv i s hs).continuousAt.continuousWithinAt)
      (fun s hs => (deriv i s ⟨hs.1,hs.2.le⟩).hasDerivWithinAt)
      (atzero i) (majorant a b c d i.castSucc).continuous.continuousOn ?_
      (fun s hs => higher s ⟨hs.1,hs.2.le⟩)
    intro s _
    have hp := (majorant a b c d i.castSucc).hasDerivAt s
    rw [derivative_majorant] at hp
    exact hp.hasDerivWithinAt
  have last (s : ℝ) (hs : s ∈ Icc 0 r) : ‖f 3 s‖ ≤ bound 3 s := by
    simpa [bound,majorant] using h3 s hs
  have estimate := step 0 (step 1 (step 2 last)) t ht
  have exact_value : bound 0 t = a + b*t + c*t^2/2 + d*t^3/6 := by
    change ((C a + C b*X + C (c/2)*X^2 + C (d/6)*X^3 : ℝ[X]).eval t) = _
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
    ring
  change ‖f 0 t‖ ≤ bound 0 t at estimate
  rwa [exact_value] at estimate

#print axioms ray_bound
run_cmd do
  for ax in ← Lean.collectAxioms ``ray_bound do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.JacobianTaylor
