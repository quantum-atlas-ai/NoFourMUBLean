module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPredictorJets
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPredictorRemainder
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPredictorCoordinates
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The actual 15 complex phasor sums projected into the 21-dimensional Euclidean Banach space
oq_supports: mub6
-/

@[expose] public section

open Matrix Set
namespace QatlibOpenQuestions.MUB6.SeedAtlas.ProjectedPredictor

open StoredJacobian PredictorJets

noncomputable def coordinate (z : Coefficients) (a b : Directions) (n : Fin 6) (t : ℝ) (i : Fin 30) : ℝ :=
  let p := rowIndex i
  let q := row (z p) (a p) (b p) n t
  if isImag i then q.im else q.re

noncomputable def projected (w : Matrix (Fin 21) (Fin 30) ℝ) (z : Coefficients) (a b : Directions)
    (n : Fin 6) (t : ℝ) : Normal :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 21 => ℝ)).symm (w*ᵥcoordinate z a b n t)

theorem coordinate_deriv (z : Coefficients) (a b : Directions) (n : Fin 5) (t : ℝ) (i : Fin 30) :
    HasDerivAt (fun s => coordinate z a b n.castSucc s i) (coordinate z a b n.succ t i) t := by
  let p := rowIndex i
  have der := derivative_row (z p) (a p) (b p) n t
  by_cases hi : isImag i=true
  · simp only [coordinate,hi,ite_true]
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t der
  · simp only [coordinate,hi]
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t der

theorem projected_deriv (w : Matrix (Fin 21) (Fin 30) ℝ) (z : Coefficients) (a b : Directions)
    (n : Fin 5) (t : ℝ) :
    HasDerivAt (projected w z a b n.castSucc) (projected w z a b n.succ t) t := by
  have raw : HasDerivAt (fun s => w*ᵥcoordinate z a b n.castSucc s) (w*ᵥcoordinate z a b n.succ t) t := by
    apply hasDerivAt_pi.mpr
    intro i
    change HasDerivAt (fun s => ∑ k, w i k*coordinate z a b n.castSucc s k)
      (∑ k, w i k*coordinate z a b n.succ t k) t
    apply HasDerivAt.fun_sum
    intro k _
    exact (coordinate_deriv z a b n t k).const_mul (w i k)
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 21 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t raw

theorem projected_norm_sq (w : Matrix (Fin 21) (Fin 30) ℝ) (z : Coefficients) (a b : Directions)
    (n : Fin 6) (t : ℝ) : ‖projected w z a b n t‖^2 =
      ∑ j, (∑ i, w j i*coordinate z a b n t i)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

/-- The origin residual in the source's Euclidean codomain follows from its three nonzero jet bounds. -/
theorem true_predictor_remainder (w : Matrix (Fin 21) (Fin 30) ℝ) (z : Coefficients) (a b : Directions)
    (r t3 t4 l5 : ℝ) (h0 : projected w z a b 0 0=0) (h1 : projected w z a b 1 0=0)
    (h2 : projected w z a b 2 0=0) (h3 : ‖projected w z a b 3 0‖≤t3)
    (h4 : ‖projected w z a b 4 0‖≤t4) (h5 : ∀ t∈Icc 0 r, ‖projected w z a b 5 t‖≤l5) :
    ∀ t∈Icc 0 r, ‖projected w z a b 0 t‖≤t3*t^3/6+t4*t^4/24+l5*t^5/120 :=
  PredictorRemainder.fifth_order_bound _ _ _ _ _ (fun i t _ => projected_deriv w z a b i t)
    h0 h1 h2 h3 h4 h5

end QatlibOpenQuestions.MUB6.SeedAtlas.ProjectedPredictor
