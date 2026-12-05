import MUB6Joint.PilotBox.WeightedPhaseChart
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasDirectNormalDerivative
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasProjectedPredictor
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.WeightedNormal
open Set Matrix
open QatlibOpenQuestions.MUB6.SeedAtlas
open DirectDifference (normalLift)
open GramContinuation (Phase CM gram)
open GramVariation (delta)
open MatchedChart (Weights Directions4 Hessian4 chart projectionWith)
open NormalBasis (normalColumn)
open PhysicalNormalMap (Parameters shift coordinates gramRow)
open ProjectedGram (centerWeights)
open ProjectedPredictor (Normal Coefficients projected projected_deriv coordinate)
open PublishedProjection (rowLinear rowDiff rawSlopes rawCurvatures rawNormals)
open StoredJacobian (P isImag rowIndex)

private theorem shift_smul (u : Directions4) (b : Hessian4) (p : Parameters)
    (z : Normal) (t : ℝ) (i : P) (k : Fin 6) :
    shift (rawSlopes u) (rawCurvatures b) (rawNormals normalColumn) (coordinates (p, t • z)) i k =
      shift (rawSlopes u) (rawCurvatures b) (rawNormals normalColumn) (coordinates (p, 0)) i k +
        t * delta (normalLift normalColumn z) i k := by
  have lift : delta (normalLift normalColumn z) i k =
      ∑ j, rawNormals normalColumn i k j * z j := by
    change rowLinear i k (∑ j, (z j) • normalColumn j) = _
    simp only [map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  rw [lift]
  change _ + (∑ j, rawNormals normalColumn i k j * (t • z) j) =
    _ + (∑ j, rawNormals normalColumn i k j * (0 : Normal) j) +
      t * ∑ j, rawNormals normalColumn i k j * z j
  simp only [PiLp.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
    PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Freeze the physical complex row weights at the quadratic predictor of this parameter. -/
noncomputable def normal_coeffs (q : Phase) (u : Directions4) (b : Hessian4) (p : Parameters) :
    Coefficients := fun i k =>
  centerWeights q i k * Complex.exp (Complex.I *
    (shift (rawSlopes u) (rawCurvatures b) (rawNormals normalColumn) (coordinates (p, 0)) i k : ℂ))

/-- The projected physical Gram equation on a normal ray has no quadratic phase term.
Its coefficients are the actual predictor phasors at the same parameter. -/
theorem projection_normal (w : Weights) (q : Phase) (u : Directions4) (b : Hessian4)
    (p : Parameters) (z : Normal) (t : ℝ) :
    projectionWith .direct w q u b (p, t • z) =
      projected w (normal_coeffs q u b p) (delta (normalLift normalColumn z)) 0 0 t := by
  have row (i : P) :
      gramRow (centerWeights q) (rawSlopes u) (rawCurvatures b) (rawNormals normalColumn)
          (coordinates (p, t • z)) i =
        PredictorJets.row (normal_coeffs q u b p i) (delta (normalLift normalColumn z) i) 0 0 t := by
    simp only [gramRow, PredictorJets.row]
    apply Finset.sum_congr rfl
    intro k _
    have c0 : PredictorJets.coeff 0 0 = 1 := rfl
    simp only [shift_smul, PredictorJets.term, c0, Polynomial.eval_one, mul_one, normal_coeffs,
      Pi.zero_apply, Complex.ofReal_zero, zero_mul, zero_div, add_zero, Complex.ofReal_add,
      Complex.ofReal_mul, mul_add, Complex.exp_add]
    simp only [mul_comm (t : ℂ) (delta (normalLift normalColumn z) i k : ℂ), mul_assoc]
  apply PiLp.ext
  intro out
  change (∑ i, w out i * (if isImag i then
    (gramRow (centerWeights q) (rawSlopes u) (rawCurvatures b) (rawNormals normalColumn)
      (coordinates (p, t • z)) (rowIndex i)).im else
    (gramRow (centerWeights q) (rawSlopes u) (rawCurvatures b) (rawNormals normalColumn)
      (coordinates (p, t • z)) (rowIndex i)).re)) =
    ∑ i, w out i * coordinate (normal_coeffs q u b p) (delta (normalLift normalColumn z)) 0 0 t i
  simp only [coordinate, row, Pi.zero_apply]

/-- An output-weighted Gram jet on the straight normal ray of the actual predictor. -/
noncomputable def normal_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Normal →L[ℝ] E) (w : Weights) (q : Phase) (u : Directions4) (b : Hessian4)
    (p : Parameters) (z : Normal) (j : Fin 6) (t : ℝ) : E :=
  C (projected w (normal_coeffs q u b p) (delta (normalLift normalColumn z)) 0 j t)

/-- The explicitly represented jets supply the weighted correction bound. The third
derivative is bounded along the original normal segment. -/
theorem from_normal_jets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Normal →L[ℝ] E) (w : Weights) (q : Phase) (u : Directions4) (b : Hessian4)
    (p : Parameters) (z : Normal) (phys : gram (chart q u b p z) = (6 : ℂ) • (1 : CM))
    (τ j0 j1 j2 j3 : ℝ)
    (h0 : ‖normal_jet C w q u b p z 0 0‖ ≤ j0)
    (h1 : ‖C z - normal_jet C w q u b p z 1 0‖ ≤ j1 * τ)
    (h2 : ‖normal_jet C w q u b p z 2 0‖ ≤ j2 * τ ^ 2)
    (h3 : ∀ t ∈ Icc (0 : ℝ) 1, ‖normal_jet C w q u b p z 3 t‖ ≤ j3 * τ ^ 3) :
    ‖C z‖ ≤ j0 + j1 * τ + j2 * τ ^ 2 / 2 + j3 * τ ^ 3 / 6 := by
  let jet := normal_jet C w q u b p z
  have step_eq (t : ℝ) : C (correction_step .direct w q u b p (t • z)) = t • C z - jet 0 t := by
    simp only [correction_step, map_sub, map_smul, projection_normal, jet, normal_jet]
  have deriv (j : Fin 5) (t : ℝ) : HasDerivAt (jet j.castSucc) (jet j.succ t) t :=
    C.hasFDerivAt.comp_hasDerivAt t (projected_deriv w (normal_coeffs q u b p)
      (delta (normalLift normalColumn z)) 0 j t)
  have df (t : ℝ) : HasDerivAt (fun s : ℝ => C (correction_step .direct w q u b p (s • z)))
      (C z - jet 1 t) t := by
    have local_deriv := ((hasDerivAt_id t).smul_const (C z)).sub (deriv 0 t)
    change HasDerivAt (fun s : ℝ => s • C z - jet 0 s)
      ((1 : ℝ) • C z - jet 1 t) t at local_deriv
    simpa only [step_eq, one_smul] using local_deriv
  have dg (t : ℝ) : HasDerivAt (fun s : ℝ => C z - jet 1 s) (-jet 2 t) t :=
    (deriv 1 t).const_sub (C z)
  have dh (t : ℝ) : HasDerivAt (fun s : ℝ => -jet 2 s) (-jet 3 t) t := (deriv 2 t).neg
  have hzero : ‖C (correction_step .direct w q u b p 0)‖ ≤ j0 := by
    have eq := step_eq 0
    simp only [zero_smul, zero_sub] at eq
    rw [eq, norm_neg]
    exact h0
  exact chart_bound .direct w q u b p z C phys _ _ _ τ j0 j1 j2 j3
    (fun t _ => df t) (fun t _ => dg t) (fun t _ => dh t) hzero h1
    (by simpa only [norm_neg] using h2) (by intro t ht; simpa only [norm_neg] using h3 t ht)

#print axioms from_normal_jets
run_cmd do
  for decl in [``projection_normal, ``from_normal_jets] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.WeightedNormal
