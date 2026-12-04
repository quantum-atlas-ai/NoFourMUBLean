import MUB6Joint.PilotBox.QuadraticRayJacobian

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.RayCoefficients
open Matrix Polynomial
open QatlibOpenQuestions.MUB6.SeedAtlas
open GramVariation (Phase delta bilinear)
open ProjectedPredictor (Coefficients projected)
open HigherJets (project)
open QuadraticRayJacobian (normalWeight)

/-- The first ray derivative of the normal action is the mixed Gram tensor at the center. -/
theorem first_at_zero (w : Matrix (Fin 21) (Fin 30) ℝ) (z : Coefficients) (a b d : Phase) :
    projected w (normalWeight z d) (delta a) (delta b) 1 0 =
      project w (bilinear (fun i k => -z i k) a d) := by
  change project w (fun i => PredictorJets.row (normalWeight z d i) (delta a i) (delta b i) 1 0) = _
  apply congrArg (project w)
  funext i
  simp only [PredictorJets.row, bilinear]
  apply Finset.sum_congr rfl
  intro k _
  have c1 (b : ℂ) : PredictorJets.coeff b 1 = C Complex.I * X := rfl
  simp only [normalWeight, PredictorJets.term, c1, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, mul_zero, zero_add, add_zero, Complex.ofReal_zero, Complex.ofReal_mul]
  ring_nf
  simp [Complex.I_sq]

#print axioms first_at_zero
run_cmd do
  for ax in ← Lean.collectAxioms ``first_at_zero do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.RayCoefficients
