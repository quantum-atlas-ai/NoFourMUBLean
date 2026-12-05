module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Actual derivatives through order five on a quadratic phase predictor
oq_supports: mub6
-/

@[expose] public section

open Polynomial
namespace QatlibOpenQuestions.MUB6.SeedAtlas.PredictorJets

/-- The argument is the instantaneous phase speed; b is its constant acceleration. -/
noncomputable def coeff (b : ℂ) : Fin 6 → ℂ[X] := ![
  1, C Complex.I*X,
  C (Complex.I*b)-X^2,
  -(C (3*b)*X)-C Complex.I*X^3,
  X^4-C (3*b^2)-C (6*Complex.I*b)*X^2,
  C (10*b)*X^3+C Complex.I*X^5-C (15*Complex.I*b^2)*X]

theorem recurrence (b x : ℂ) (n : Fin 5) :
    Complex.I*x*(coeff b n.castSucc).eval x + b*((coeff b n.castSucc).derivative.eval x) =
      (coeff b n.succ).eval x := by
  fin_cases n <;> simp [coeff,Polynomial.derivative_mul,Polynomial.derivative_pow] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- A physical complex row-pair weight multiplied by the phase along the published quadratic curve. -/
noncomputable def term (z a b : ℂ) (n : Fin 6) (t : ℂ) : ℂ :=
  z*Complex.exp (Complex.I*(a*t+b*t^2/2))*(coeff b n).eval (a+b*t)

theorem derivative_term (z a b t : ℂ) (n : Fin 5) :
    HasDerivAt (term z a b n.castSucc) (term z a b n.succ t) t := by
  have speed : HasDerivAt (fun t : ℂ => a+b*t) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add a
  have arg : HasDerivAt (fun t : ℂ => Complex.I*(a*t+b*t^2/2)) (Complex.I*(a+b*t)) t := by
    convert ((((hasDerivAt_id t).const_mul a).add ((((hasDerivAt_id t).pow 2).const_mul b).div_const 2)).const_mul Complex.I) using 1 <;> first | rfl | (dsimp; ring)
  have prod := (arg.cexp.const_mul z).mul (((coeff b n.castSucc).hasDerivAt (a+b*t)).comp t speed)
  change HasDerivAt _ (z*Complex.exp (Complex.I*(a*t+b*t^2/2))*_) _
  rw [←recurrence b (a+b*t) n]
  convert prod using 1 <;> first | rfl | (dsimp [term]; ring)

noncomputable def row (z : Fin 6→ℂ) (a b : Fin 6→ℝ) (n : Fin 6) (t : ℝ) : ℂ :=
  ∑ k, term (z k) (a k) (b k) n t

/-- The same six weighted phasors supply every real-time derivative required by the predictor. -/
theorem derivative_row (z : Fin 6→ℂ) (a b : Fin 6→ℝ) (n : Fin 5) (t : ℝ) :
    HasDerivAt (row z a b n.castSucc) (row z a b n.succ t) t := by
  apply HasDerivAt.fun_sum
  intro k _
  exact (derivative_term (z k) (a k) (b k) (t:ℂ) n).comp_ofReal

end QatlibOpenQuestions.MUB6.SeedAtlas.PredictorJets
