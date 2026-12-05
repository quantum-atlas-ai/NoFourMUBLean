import MUB6Joint.PilotBox.FirstOrderGram
import MUB6Joint.PilotBox.QuadraticRayJacobian
import MUB6Joint.PilotBox.TangentControl2346

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.CenterJets2346
open Matrix Polynomial
open QatlibOpenQuestions.MUB6.SeedAtlas QatlibOpenQuestions.MUB6.FourierSeedReuse
open DirectDifference (centerProducts normalLift rowDerivative)
open GramVariation (Phase delta)
open ProjectedPredictor (Normal projected)
open PhysicalNormalMap (Parameters)
open HigherJets (project)
open NormalBasis (normalColumn frame_int expanded xscale)
open QuadraticRayJacobian (normalWeight)
open TangentArithmetic
open FirstOrderGram (horizontalDirection phaseColumns)

private abbrev u := Group00.seed2346.frame
private abbrev m := Group00FrameData.frame2346
private abbrev src := MUB6Joint.PilotBox.Seed2346.tables
private abbrev inv := TangentArithmetic.Seed2346.inverse

private theorem normal_origin (w : Matrix (Fin 21) (Fin 30) ℝ) (h : Matrix (Fin 6) (Fin 6) ℂ)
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

private theorem tangent_origin (w : Matrix (Fin 21) (Fin 30) ℝ) (h : Matrix (Fin 6) (Fin 6) ℂ)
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

private theorem normal_direction (v : Normal) :
    normalLift normalColumn v = horizontalDirection expanded xscale v := by
  have rep (j : Fin 21) : normalColumn j = phaseColumns expanded xscale j := by
    ext a b
    exact frame_int (a,b) j
  simp only [normalLift, horizontalDirection, rep]

/-- For the exact physical phase products the center normal defect has the same bound as the dyadic check. -/
theorem jac_origin (actual : Matrix (Fin 6) (Fin 6) ℂ)
    (in_box : ∀ i j, (box src (1/2^26) i j).Mem (actual i j))
    (a b : Phase) (v : Normal) :
    ‖v-projected (TangentDefect.leftMatrix inv)
      (normalWeight (centerProducts actual) (normalLift normalColumn v)) (delta a) (delta b) 0 0‖ ≤
      ‖v‖/2048 := by
  rw [normal_origin, normal_direction, FirstOrderGram.action]
  exact TangentArithmetic.Seed2346.physical_defect actual in_box v

/-- The projected physical first tangent jet lies within the exact seed-2346 residual allowance. -/
theorem residual_origin (actual : Matrix (Fin 6) (Fin 6) ℂ)
    (in_box : ∀ i j, (box src (1/2^26) i j).Mem (actual i j))
    (p : Parameters) (b : Phase) :
    ‖projected (TangentDefect.leftMatrix inv) (centerProducts actual)
      (delta (horizontalDirection (corrected u m) (correctedScale u) p)) (delta b) 1 0‖ ≤
        (1/65536 : ℝ)*‖p‖ := by
  rw [tangent_origin, FirstOrderGram.action]
  refine (TangentControl2346.projection _).trans ?_
  refine (mul_le_mul_of_nonneg_left (TangentControl2346.tangent_residual actual in_box p) (by norm_num)).trans_eq ?_
  ring

#print axioms jac_origin
#print axioms residual_origin
run_cmd do
  for nm in [``jac_origin,``residual_origin] do
    for ax in ← Lean.collectAxioms nm do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.CenterJets2346
