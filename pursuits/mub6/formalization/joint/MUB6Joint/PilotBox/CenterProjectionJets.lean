import MUB6Joint.PilotBox.FirstOrderGram
import MUB6Joint.PilotBox.QuadraticRayJacobian
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.CenterProjectionJets
open Matrix Polynomial
open QatlibOpenQuestions.MUB6.SeedAtlas
open DirectDifference (centerProducts normalLift rowDerivative)
open GramVariation (Phase delta)
open ProjectedPredictor (Normal projected)
open HigherJets (project)
open NormalBasis (normalColumn frame_int expanded xscale)
open QuadraticRayJacobian (normalWeight)
open FirstOrderGram (horizontalDirection phaseColumns)

/-- The normal-action coefficient at the center is the physical projected derivative. -/
theorem normal_origin (w : Matrix (Fin 21) (Fin 30) ℝ) (h : Matrix (Fin 6) (Fin 6) ℂ)
    (a b v : Phase) :
    projected w (normalWeight (centerProducts h) v) (delta a) (delta b) 0 0 =
      project w (rowDerivative (centerProducts h) 0 v) := by
  change project w (fun i => PredictorJets.row (normalWeight (centerProducts h) v i) (delta a i) (delta b i) 0 0) = _
  apply congrArg (project w)
  funext i
  simp only [PredictorJets.row, rowDerivative]
  apply Finset.sum_congr rfl
  intro k _
  have c (y : ℂ) : PredictorJets.coeff y 0 = 1 := rfl
  have zero : delta (0 : Phase) i k = 0 := by simp [delta]
  simp [PredictorJets.term, normalWeight, c, zero]
  ring

/-- The first predictor coefficient at the center is the physical projected derivative. -/
theorem tangent_origin (w : Matrix (Fin 21) (Fin 30) ℝ) (h : Matrix (Fin 6) (Fin 6) ℂ)
    (a b : Phase) :
    projected w (centerProducts h) (delta a) (delta b) 1 0 =
      project w (rowDerivative (centerProducts h) 0 a) := by
  change project w (fun i => PredictorJets.row (centerProducts h i) (delta a i) (delta b i) 1 0) = _
  apply congrArg (project w)
  funext i
  simp only [PredictorJets.row, rowDerivative]
  apply Finset.sum_congr rfl
  intro k _
  have c (y : ℂ) : PredictorJets.coeff y 1 = C Complex.I * X := rfl
  have zero : delta (0 : Phase) i k = 0 := by simp [delta]
  simp [PredictorJets.term, c, zero]
  ring

/-- The frozen normal direction is the vector of exact normal-basis columns. -/
theorem normal_direction (v : Normal) :
    normalLift normalColumn v = horizontalDirection expanded xscale v := by
  have rep (j : Fin 21) : normalColumn j = phaseColumns expanded xscale j := by
    ext a b
    exact frame_int (a,b) j
  simp only [normalLift, horizontalDirection, rep]


run_cmd do
  for decl in #[``normal_origin, ``tangent_origin, ``normal_direction] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.CenterProjectionJets
