module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Fifth-order Banach-valued predictor remainder with the full factorial denominator
oq_supports: mub6
-/

@[expose] public section

open Polynomial Set
namespace QatlibOpenQuestions.MUB6.SeedAtlas.PredictorRemainder

noncomputable def majorant (a b c : ℝ) : Fin 6 → ℝ[X] := ![
  C (a/6)*X^3+C (b/24)*X^4+C (c/120)*X^5,
  C (a/2)*X^2+C (b/6)*X^3+C (c/24)*X^4,
  C a*X+C (b/2)*X^2+C (c/6)*X^3,
  C a+C b*X+C (c/2)*X^2,
  C b+C c*X, C c]

theorem derivative_majorant (a b c t : ℝ) (i : Fin 5) :
    ((majorant a b c i.castSucc).derivative).eval t=(majorant a b c i.succ).eval t := by
  fin_cases i <;> simp [majorant,Polynomial.derivative_mul,Polynomial.derivative_pow] <;> ring

/-- Integrate a true derivative bound along the entire physical radius without replacing its factorial by a looser one. -/
theorem fifth_order_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Fin 6→ℝ→E) (r a b c : ℝ)
    (deriv : ∀ (i : Fin 5) t, t∈Icc 0 r → HasDerivAt (f i.castSucc) (f i.succ t) t)
    (h0 : f 0 0=0) (h1 : f 1 0=0) (h2 : f 2 0=0)
    (h3 : ‖f 3 0‖≤a) (h4 : ‖f 4 0‖≤b) (h5 : ∀ t∈Icc 0 r, ‖f 5 t‖≤c) :
    ∀ t∈Icc 0 r, ‖f 0 t‖ ≤ a*t^3/6+b*t^4/24+c*t^5/120 := by
  let bound (i : Fin 6) (t : ℝ) := (majorant a b c i).eval t
  have atzero (i : Fin 5) : ‖f i.castSucc 0‖≤bound i.castSucc 0 := by
    fin_cases i <;> simp [bound,majorant,h0,h1,h2,h3,h4]
  have step (i : Fin 5) (higher : ∀ t∈Icc 0 r, ‖f i.succ t‖≤bound i.succ t) :
      ∀ t∈Icc 0 r, ‖f i.castSucc t‖≤bound i.castSucc t := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary' (fun t ht => (deriv i t ht).continuousAt.continuousWithinAt)
      (fun t ht => (deriv i t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt) (atzero i)
      (majorant a b c i.castSucc).continuous.continuousOn ?_ (fun t ht => higher t ⟨ht.1,ht.2.le⟩)
    intro t _
    have hp := (majorant a b c i.castSucc).hasDerivAt t
    rw [derivative_majorant] at hp
    exact hp.hasDerivWithinAt
  have last (t : ℝ) (ht : t∈Icc 0 r) : ‖f 5 t‖≤bound 5 t := by simpa [bound,majorant] using h5 t ht
  intro t ht
  have whole := step 0 (step 1 (step 2 (step 3 (step 4 last)))) t ht
  have value : bound 0 t = a*t^3/6+b*t^4/24+c*t^5/120 := by
    change ((C (a/6)*X^3+C (b/24)*X^4+C (c/120)*X^5:ℝ[X]).eval t)=_
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
    ring
  rw [←value]
  exact whole

end QatlibOpenQuestions.MUB6.SeedAtlas.PredictorRemainder
