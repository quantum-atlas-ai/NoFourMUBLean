import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasProjectedPredictor
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGramVariation
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasMatchedPhaseError
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasMatchedChart
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.PhysicalRay
open Matrix Polynomial
open QatlibOpenQuestions.MUB6.SeedAtlas
open PhysicalNormalMap
open GramVariation (delta)
open ProjectedPredictor (Normal projected coordinate)
open GramContinuation (Phase)
open MatchedChart (Weights Directions4 Hessian4 projectionWith)
open MatchedPhaseError (tangent quadratic)
open NormalBasis (normalColumn)
open ProjectedGram (centerWeights)
open PublishedProjection (rowLinear rowDiff rawSlopes rawCurvatures rawNormals)
open StoredJacobian (P rowIndex isImag)

/-- The physical phase change along a parameter ray is its linear part and half its quadratic part. -/
theorem shift_eq (u : Directions4) (h : Hessian4) (p : Parameters) (t : ℝ) (i : P) (k : Fin 6) :
    shift (rawSlopes u) (rawCurvatures h) (rawNormals normalColumn) (coordinates (t • p,0)) i k =
      delta (tangent u p) i k * t + delta (quadratic h p) i k * t^2 / 2 := by
  have linear : delta (tangent u p) i k = ∑ j, p j * rowDiff (u j) i k := by
    change rowLinear i k (∑ j, p j • u j) = _
    simp only [map_sum, map_smul, smul_eq_mul]
    rfl
  have quad : delta (quadratic h p) i k = ∑ j, ∑ l, (p j * p l) * rowDiff (h j l) i k := by
    change rowLinear i k (∑ j, ∑ l, (p j * p l) • h j l) = _
    simp only [map_sum, map_smul, smul_eq_mul]
    rfl
  have lin_t : (∑ j, rowDiff (u j) i k * (t*p j)) = (∑ j, p j * rowDiff (u j) i k) * t := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have quad_t :
      (∑ j, ∑ l, rowDiff (h j l) i k * (t*p j) * (t*p l)) =
        (∑ j, ∑ l, (p j * p l) * rowDiff (h j l) i k) * t^2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [linear, quad]
  change (∑ j, rowDiff (u j) i k * ((t • p) j)) +
    (∑ j, ∑ l, rowDiff (h j l) i k * ((t • p) j) * ((t • p) l))/2 +
      (∑ j, rawNormals normalColumn i k j * ((0 : Normal) j)) = _
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  rw [lin_t, quad_t]

/-- The analytic predictor along a parameter ray is the actual projected Gram equation. -/
theorem residual (w : Weights) (q : Phase) (u : Directions4) (h : Hessian4)
    (p : Parameters) (t : ℝ) :
    projectionWith .direct w q u h (t • p, 0) =
      projected w (centerWeights q) (delta (tangent u p)) (delta (quadratic h p)) 0 t := by
  have row (i : P) :
      gramRow (centerWeights q) (rawSlopes u) (rawCurvatures h) (rawNormals normalColumn)
        (coordinates (t • p, 0)) i =
      PredictorJets.row (centerWeights q i) (delta (tangent u p) i) (delta (quadratic h p) i) 0 t := by
    simp only [gramRow, PredictorJets.row]
    apply Finset.sum_congr rfl
    intro k _
    have c0 (b : ℂ) : PredictorJets.coeff b 0 = 1 := rfl
    simp only [shift_eq, PredictorJets.term, c0, Polynomial.eval_one, mul_one,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_pow]
  apply PiLp.ext
  intro out
  change (∑ i, w out i * (if isImag i then
      (gramRow (centerWeights q) (rawSlopes u) (rawCurvatures h) (rawNormals normalColumn)
        (coordinates (t • p, 0)) (rowIndex i)).im else
      (gramRow (centerWeights q) (rawSlopes u) (rawCurvatures h) (rawNormals normalColumn)
        (coordinates (t • p, 0)) (rowIndex i)).re)) =
      ∑ i, w out i * coordinate (centerWeights q) (delta (tangent u p)) (delta (quadratic h p)) 0 t i
  simp only [row, coordinate]

#print axioms residual
run_cmd do
  for ax in ← Lean.collectAxioms ``residual do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.PhysicalRay
