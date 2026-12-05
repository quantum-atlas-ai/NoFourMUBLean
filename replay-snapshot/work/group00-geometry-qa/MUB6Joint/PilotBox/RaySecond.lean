import MUB6Joint.PilotBox.QuadraticRayJacobian

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.RaySecond
open Matrix Polynomial
open QatlibOpenQuestions.MUB6.SeedAtlas
open GramVariation (Phase delta bilinear trilinear)
open ProjectedPredictor (Coefficients projected)
open HigherJets (project)
open QuadraticRayJacobian (normalWeight)

/-- The second normal-action jet consists of the ambient mixed Hessian and third derivative. -/
theorem normal_at_zero (w : Matrix (Fin 21) (Fin 30) ℝ) (z : Coefficients) (a b d : Phase) :
    projected w (normalWeight z d) (delta a) (delta b) 2 0 =
      project w (bilinear (fun i k => -z i k) b d) +
        project w (trilinear (fun i k => -Complex.I*z i k) a a d) := by
  change project w (fun i => PredictorJets.row (normalWeight z d i) (delta a i) (delta b i) 2 0) = _
  rw [← map_add]
  apply congrArg (project w)
  funext i
  simp only [PredictorJets.row, bilinear, trilinear, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have c2 (b : ℂ) : PredictorJets.coeff b 2 = C (Complex.I*b) - X^2 := rfl
  simp only [normalWeight, PredictorJets.term, c2, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, mul_zero, zero_add, add_zero,
    Complex.ofReal_zero, Complex.ofReal_mul]
  ring_nf
  simp [Complex.I_sq]
  ring

#print axioms normal_at_zero
run_cmd do
  for ax in ← Lean.collectAxioms ``normal_at_zero do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.RaySecond
