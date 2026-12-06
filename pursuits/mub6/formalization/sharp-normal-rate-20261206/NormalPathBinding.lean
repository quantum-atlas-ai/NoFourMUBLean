import MUB6Joint.RayNormalBinding
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasProjectedPredictor
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.DirectDifference.Ray
open StoredJacobian GramVariation PhysicalNormalMap PublishedProjection ProjectedGram
open ProjectedPredictor (Normal projected coordinate Directions)
open ExactCenterGram (pack)
open DirectDifference PredictorJets

theorem displacement_normal_ray (u : Fin 4 → Phase) (h : Fin 4 → Fin 4 → Phase)
    (d : Fin 21 → Phase) (p : Parameters) (v : Normal) (t : ℝ) (i : P) (k : Fin 6) :
    delta (displacement u h d p (t•v)) i k =
      delta (displacement u h d p 0) i k+t*delta (normalLift d v) i k := by
  rw [normal_lift_delta]
  change rowDiff (phaseAt 0 u h d (coordinates (p,t•v))) i k =
    rowDiff (phaseAt 0 u h d (coordinates (p,0))) i k+_
  rw [phase_delta,phase_delta]
  have zero : rowDiff (0:Phase) i k=0 := sub_self 0
  simp only [zero,zero_add]
  change (_+_+∑ j, rawNormals d i k j*(t*v j)) =
    (_+_+∑ j,rawNormals d i k j*0)+t*∑ j,rawNormals d i k j*v j
  have prod (j : Fin 21) : rawNormals d i k j*(t*v j)=t*(rawNormals d i k j*v j) := by ring
  simp only [prod,Finset.mul_sum,mul_zero,Finset.sum_const_zero,add_zero]
  rfl

noncomputable def shiftedWeights (z : P → Fin 6 → ℂ)
    (u : Fin 4 → Phase) (h : Fin 4 → Fin 4 → Phase) (d : Fin 21 → Phase)
    (p : Parameters) (v : Normal) (i : P) (k : Fin 6) : ℂ :=
  weights z d v i k*Complex.exp (Complex.I*(delta (displacement u h d p 0) i k:ℂ))

def normalSpeed (d : Fin 21 → Phase) (v : Normal) : Directions :=
  fun i k => ∑ j, rawNormals d i k j*v j

theorem row_derivative_normal_ray (z : P → Fin 6 → ℂ) (u : Fin 4 → Phase)
    (h : Fin 4 → Fin 4 → Phase) (d : Fin 21 → Phase)
    (p : Parameters) (v q : Normal) (t : ℝ) (i : P) :
    rowDerivative z (displacement u h d p (t•q)) (normalLift d v) i =
      PredictorJets.row (shiftedWeights z u h d p v i) (normalSpeed d q i) (fun _ => 0) 0 t := by
  unfold rowDerivative PredictorJets.row
  apply Finset.sum_congr rfl
  intro k _
  rw [displacement_normal_ray,normal_lift_delta,normal_lift_delta]
  simp only [shiftedWeights,weights,normalSpeed,term,coeff,Matrix.cons_val_zero,Polynomial.eval_one,mul_one,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_zero,zero_mul,zero_div,add_zero]
  rw [mul_add,Complex.exp_add]
  ring

/-- After moving the source parameter, the genuine normal derivative follows
the same phasor equation on an independent linear normal ray. -/
theorem applied_normal_ray (w : Matrix (Fin 21) (Fin 30) ℝ) (z : P → Fin 6 → ℂ)
    (u : Fin 4 → Phase) (h : Fin 4 → Fin 4 → Phase) (d : Fin 21 → Phase)
    (p : Parameters) (v q : Normal) (t : ℝ) :
    (fderiv ℝ (equation w z (rawSlopes u) (rawCurvatures h) (rawNormals d)) (p,t•q) ∘L
      ContinuousLinearMap.inr ℝ Parameters Normal) v =
      projected w (shiftedWeights z u h d p v) (normalSpeed d q) (fun _ _ => 0) 0 t := by
  rw [derivative_apply]
  unfold projected
  apply congrArg
  congr 1
  funext i
  simp only [pack,ProjectedPredictor.coordinate,row_derivative_normal_ray]

#print axioms applied_normal_ray
run_cmd do
  for x in [``displacement_normal_ray,``row_derivative_normal_ray,``applied_normal_ray] do
    for ax in ← Lean.collectAxioms x do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.DirectDifference.Ray
