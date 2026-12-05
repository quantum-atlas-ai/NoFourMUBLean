import MUB6Joint.PilotBox.QuadraticJetMajorant
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasDirectPhaseVariation

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.PredictorOriginJets
open Matrix Polynomial
open QatlibOpenQuestions.MUB6.SeedAtlas
open GramVariation (Phase delta mixed bilinear trilinear)
open ProjectedPredictor (Coefficients projected)
open HigherJets (project rotate stepWeights)
open DirectDifference (rowDerivative)

/-- The second predictor jet uses the genuine linear Gram action on the
quadratic coefficient and the ambient Gram Hessian on the tangent. -/
theorem second (w : Matrix (Fin 21) (Fin 30) ℝ) (z : Coefficients) (a b : Phase) :
    projected w z (delta a) (delta b) 2 0 =
      project w (rowDerivative z 0 b) - project w (bilinear z a a) := by
  change project w (fun i => PredictorJets.row (z i) (delta a i) (delta b i) 2 0) = _
  rw [← map_sub]
  apply congrArg (project w)
  funext i
  simp only [PredictorJets.row, rowDerivative, bilinear, Pi.sub_apply, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have c (B : ℂ) : PredictorJets.coeff B 2 = C (Complex.I*B)-X^2 := rfl
  have zero : delta (0 : Phase) i k = 0 := by simp [delta]
  simp [PredictorJets.term, c, zero]
  ring

/-- The third predictor jet combines the mixed Hessian and the rotated cubic tensor. -/
theorem third (w : Matrix (Fin 21) (Fin 30) ℝ) (z : Coefficients) (a b : Phase) :
    projected w z (delta a) (delta b) 3 0 =
      -(3:ℝ) • project w (bilinear z a b) - project w (trilinear (rotate z) a a a) := by
  change project w (fun i => PredictorJets.row (z i) (delta a i) (delta b i) 3 0) = _
  rw [← map_smul, ← map_sub]
  apply congrArg (project w)
  funext i
  simp only [PredictorJets.row, bilinear, trilinear, Pi.sub_apply, Pi.smul_apply,
    Complex.real_smul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have c (B : ℂ) : PredictorJets.coeff B 3 = -(C (3*B)*X)-C Complex.I*X^3 := rfl
  simp [PredictorJets.term, c, rotate]
  ring

/-- The fourth jet at the origin has the three quadratic pairings,
the six mixed terms, and the pure fourfold tangent term. -/
theorem fourth (w : Matrix (Fin 21) (Fin 30) ℝ) (z : Coefficients) (a b : Phase) :
    projected w z (delta a) (delta b) 4 0 =
      project w (mixed z a a [a,a]) - (3:ℝ) • project w (mixed z b b []) -
        (6:ℝ) • project w (mixed (rotate z) a a [b]) := by
  have h : stepWeights z a b 0 = z := by
    funext i k
    simp [stepWeights]
  simpa only [zero_smul, add_zero, h] using HigherJets.fourth_formula w z a b 0

#print axioms second
#print axioms third
#print axioms fourth
run_cmd do
  for root in [``second,``third,``fourth] do
    for ax in ← Lean.collectAxioms root do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.PredictorOriginJets
