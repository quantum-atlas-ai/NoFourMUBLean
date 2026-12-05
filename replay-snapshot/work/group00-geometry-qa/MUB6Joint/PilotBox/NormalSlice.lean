import MUB6Joint.PilotBox.QuadraticRayJacobian
import MUB6Joint.PilotBox.NormalTaylor
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasDirectNormalDerivative

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.NormalSlice
open Matrix Polynomial Set
open QatlibOpenQuestions.MUB6.SeedAtlas
open GramContinuation (Phase)
open DirectDifference (derivative_apply displacement normalLift rowDerivative)
open PhysicalNormalMap (Parameters equation)
open ProjectedPredictor (Normal Coefficients projected projected_deriv)
open MatchedChart (Weights Directions4 Hessian4 chart chart_add projectionWith)
open ProjectedGram (centerWeights)
open PublishedProjection (rawSlopes rawCurvatures rawNormals)
open NormalBasis (normalColumn normalCombination)
open GramVariation (delta mixed bilinear factors)
open HigherJets (project stepWeights rotate tailNorm)
open MatchedPhaseError (flatten)
open QuadraticRayJacobian (normalWeight)
open StoredJacobian (P)

/-- At a fixed parameter the offset only changes the physical row products by the phase displacement. -/
noncomputable def weights (q : Phase) (u : Directions4) (h : Hessian4) (p : Parameters) : Coefficients :=
  fun i k => centerWeights q i k * Complex.exp
    (Complex.I * (delta (displacement u h normalColumn p 0) i k : ℂ))

private theorem slice_delta (u : Directions4) (h : Hessian4) (p : Parameters)
    (z : Normal) (t : ℝ) (i : P) (k : Fin 6) :
    delta (displacement u h normalColumn p (t • z)) i k =
      delta (displacement u h normalColumn p 0) i k + t * delta (normalLift normalColumn z) i k := by
  have shift : chart 0 u h p (t • z) = displacement u h normalColumn p 0 + t • normalLift normalColumn z := by
    rw [chart_add]
    change chart 0 u h p 0 + normalCombination (fun j => (t • z) j) =
      chart 0 u h p 0 + t • normalLift normalColumn z
    simp only [normalCombination, normalLift, PiLp.smul_apply, smul_eq_mul,
      Finset.smul_sum, smul_smul]
  change delta (chart 0 u h p (t • z)) i k = _
  rw [shift]
  simp only [delta, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The normal derivative at each point of a normal slice is its actual projected Gram action. -/
theorem action (w : Weights) (q : Phase) (u : Directions4) (h : Hessian4) (p : Parameters)
    (z v : Normal) (t : ℝ) :
    (fderiv ℝ (projectionWith .direct w q u h) (p,t • z) ∘L ContinuousLinearMap.inr ℝ Parameters Normal) v =
      projected w (normalWeight (weights q u h p) (normalLift normalColumn v))
        (delta (normalLift normalColumn z)) (delta (0 : Phase)) 0 t := by
  rw [show projectionWith .direct w q u h =
    equation w (centerWeights q) (rawSlopes u) (rawCurvatures h) (rawNormals normalColumn) from rfl]
  rw [derivative_apply]
  change project w (rowDerivative (centerWeights q) (displacement u h normalColumn p (t • z))
      (normalLift normalColumn v)) =
    project w (fun i => PredictorJets.row (normalWeight (weights q u h p) (normalLift normalColumn v) i)
      (delta (normalLift normalColumn z) i) (delta (0 : Phase) i) 0 t)
  apply congrArg (project w)
  funext i
  simp only [rowDerivative, PredictorJets.row]
  apply Finset.sum_congr rfl
  intro k _
  have c0 : PredictorJets.coeff (0 : ℂ) 0 = 1 := rfl
  have zero : delta (0 : Phase) i k = 0 := by simp [delta]
  simp only [slice_delta, weights, normalWeight, PredictorJets.term, zero, Complex.ofReal_zero,
    c0, Polynomial.eval_one, mul_one, zero_mul, add_zero, Complex.ofReal_add, Complex.ofReal_mul,
    mul_add, Complex.exp_add]
  rw [mul_comm (t : ℂ)]
  ring

/-- The second slice derivative of the normal action is a projected third Gram derivative. -/
theorem second (w : Weights) (z : Coefficients) (a d : Phase) (t : ℝ) :
    projected w (normalWeight z d) (delta a) (delta (0 : Phase)) 2 t =
      project w (mixed (fun i k => -rotate (stepWeights z a 0 t) i k) a a [d]) := by
  change project w (fun i => PredictorJets.row (normalWeight z d i) (delta a i) (delta (0 : Phase) i) 2 t) = _
  apply congrArg (project w)
  funext i
  simp only [PredictorJets.row, mixed, bilinear]
  apply Finset.sum_congr rfl
  intro k _
  have c2 : PredictorJets.coeff (0 : ℂ) 2 = C (Complex.I*0) - X^2 := rfl
  have zero : delta (0 : Phase) i k = 0 := by simp [delta]
  simp only [normalWeight, PredictorJets.term, zero, Complex.ofReal_zero, c2, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_zero, zero_mul, zero_div, add_zero,
    zero_sub, factors, List.foldr, mul_one, stepWeights, rotate, Complex.ofReal_mul]
  ring

/-- A uniform third Gram bound provides the quadratic remainder in the normal-action variation. -/
theorem increment (w : Weights)
    (nw : ∀ x : EuclideanSpace ℝ (Fin 30), ‖Matrix.toEuclideanLin w x‖ ≤ 16 * ‖x‖)
    (z : Coefficients) (hz : ∀ i k, ‖z i k‖ ≤ 1)
    (a d : Phase) (r k₁ : ℝ)
    (first : ‖projected w (normalWeight z d) (delta a) (delta (0 : Phase)) 1 0‖ ≤ k₁)
    (t : ℝ) (ht : t ∈ Icc 0 r) :
    ‖projected w (normalWeight z d) (delta a) (delta (0 : Phase)) 0 t -
      projected w (normalWeight z d) (delta a) (delta (0 : Phase)) 0 0‖ ≤
      k₁*t + (16*5*‖flatten a‖^2*‖flatten d‖)*t^2/2 := by
  let F := projected w (normalWeight z d) (delta a) (delta (0 : Phase))
  apply NormalTaylor.increment (F 0) (F 1) (F 2) r k₁ _
    (fun s _ => projected_deriv w (normalWeight z d) (delta a) (delta (0 : Phase)) 0 s)
    (fun s _ => projected_deriv w (normalWeight z d) (delta a) (delta (0 : Phase)) 1 s) first _ t ht
  intro s _
  have h (i k) : ‖-rotate (stepWeights z a 0 s) i k‖ ≤ 1 := by
    simpa [rotate, norm_mul] using step_norm z hz a 0 s i k
  change ‖projected w (normalWeight z d) (delta a) (delta (0 : Phase)) 2 s‖ ≤ _
  rw [second]
  refine (QuadraticJetMajorant.mixed_operator w nw _ h a a [d] 5 (by norm_num) (by norm_num)).trans_eq ?_
  simp only [tailNorm, mul_one]
  ring

#print axioms action
#print axioms increment
run_cmd do
  for nm in [``action,``second,``increment] do
    for ax in ← Lean.collectAxioms nm do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.NormalSlice
