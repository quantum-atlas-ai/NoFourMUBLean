import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasDirectNormalDerivative
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasProjectedPredictor
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.DirectDifference.Ray
open StoredJacobian GramVariation PhysicalNormalMap PublishedProjection ProjectedGram
open ProjectedPredictor (Normal projected coordinate)
open ExactCenterGram (pack)
open DirectDifference PredictorJets

private theorem shift_ray' (s : Slope) (h : Curvature) (d : Normals)
    (p : Parameters) (t : ℝ) (i : P) (k : Fin 6) :
    shift s h d (coordinates (t • p, 0)) i k =
      velocity s (fun j => p j) i k * t +
        acceleration h (fun j => p j) i k * t^2 / 2 := by
  change (∑ j, s i k j * (t * p j)) +
    (∑ j, ∑ l, h i k j l * (t * p j) * (t * p l)) / 2 +
    (∑ j, d i k j * 0) = _
  have linear (j : Fin 4) : s i k j * (t * p j) = (s i k j * p j) * t := by ring
  have quad (j l : Fin 4) :
      h i k j l * (t*p j) * (t*p l) = (h i k j l*p j*p l)*t^2 := by ring
  simp only [linear, quad, mul_zero, Finset.sum_const_zero, add_zero,
    ← Finset.sum_mul, velocity, acceleration]

theorem displacement_ray (u : Fin 4 → Phase) (h : Fin 4 → Fin 4 → Phase)
    (d : Fin 21 → Phase) (p : Parameters) (t : ℝ) (i : P) (k : Fin 6) :
    delta (displacement u h d (t•p) 0) i k =
      velocity (rawSlopes u) (fun j => p j) i k*t +
      acceleration (rawCurvatures h) (fun j => p j) i k*t^2/2 := by
  change rowDiff (phaseAt 0 u h d (coordinates (t•p,0))) i k=_
  rw [phase_delta,shift_ray']
  simp [rowDiff]

theorem normal_lift_delta (d : Fin 21 → Phase) (v : Normal) (i : P) (k : Fin 6) :
    delta (normalLift d v) i k = ∑ j, rawNormals d i k j*v j := by
  change rowLinear i k (∑ j, (v j) • d j) = _
  simp only [map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  change v j * rowDiff (d j) i k = rowDiff (d j) i k * v j
  exact mul_comm _ _

noncomputable def weights (z : P → Fin 6 → ℂ) (d : Fin 21 → Phase) (v : Normal)
    (i : P) (k : Fin 6) : ℂ :=
  z i k*(Complex.I*((∑ j, rawNormals d i k j*v j:ℝ):ℂ))

theorem row_derivative_ray (z : P → Fin 6 → ℂ) (u : Fin 4 → Phase)
    (h : Fin 4 → Fin 4 → Phase) (d : Fin 21 → Phase)
    (p : Parameters) (v : Normal) (t : ℝ) (i : P) :
    rowDerivative z (displacement u h d (t•p) 0) (normalLift d v) i =
      PredictorJets.row (weights z d v i) (velocity (rawSlopes u) (fun j => p j) i)
        (acceleration (rawCurvatures h) (fun j => p j) i) 0 t := by
  unfold rowDerivative PredictorJets.row
  apply Finset.sum_congr rfl
  intro k _
  rw [displacement_ray,normal_lift_delta]
  simp only [weights,term,coeff,Matrix.cons_val_zero,Polynomial.eval_one,mul_one,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_ofNat]
  ring

/-- The actual normal derivative applied to a fixed normal direction is an
ordinary projected phasor curve with the source normal weight frozen. -/
theorem applied_ray (w : Matrix (Fin 21) (Fin 30) ℝ) (z : P → Fin 6 → ℂ)
    (u : Fin 4 → Phase) (h : Fin 4 → Fin 4 → Phase) (d : Fin 21 → Phase)
    (p : Parameters) (v : Normal) (t : ℝ) :
    (fderiv ℝ (equation w z (rawSlopes u) (rawCurvatures h) (rawNormals d)) (t•p,0) ∘L
      ContinuousLinearMap.inr ℝ Parameters Normal) v =
      projected w (weights z d v) (velocity (rawSlopes u) (fun j => p j))
        (acceleration (rawCurvatures h) (fun j => p j)) 0 t := by
  rw [derivative_apply]
  unfold projected
  apply congrArg
  congr 1
  funext i
  simp only [pack,ProjectedPredictor.coordinate,row_derivative_ray]

#print axioms applied_ray
run_cmd do
  for x in [``displacement_ray,``normal_lift_delta,``row_derivative_ray,``applied_ray] do
    for ax in ← Lean.collectAxioms x do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.DirectDifference.Ray
