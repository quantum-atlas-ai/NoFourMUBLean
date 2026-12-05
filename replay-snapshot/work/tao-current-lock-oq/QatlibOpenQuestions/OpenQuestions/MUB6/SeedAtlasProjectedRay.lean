module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPhysicalNormalMap
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasProjectedPredictor
import Mathlib.Tactic.Ring

/-!
# Identification of the projected ray with the zero-normal slice of the chart
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace QatlibOpenQuestions.MUB6.SeedAtlas.PhysicalNormalMap
open Matrix ProjectedPredictor StoredJacobian

/-- Along a ray the physical phase increment has linear speed and quadratic acceleration. -/
private theorem shift_ray (s : Slope) (h : Curvature) (d : Normals)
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

/-- Evaluating the true normal equation at zero correction equals the value, at the
same real parameter, of the phasor curve whose derivatives enter the Taylor certificate. -/
theorem equation_ray (w : Matrix (Fin 21) (Fin 30) ℝ) (z : Coefficients)
    (s : Slope) (h : Curvature) (d : Normals) (p : Parameters) (t : ℝ) :
    equation w z s h d (t • p, 0) =
      projected w z (velocity s (fun j => p j)) (acceleration h (fun j => p j)) 0 t := by
  have row (i : P) : gramRow z s h d (coordinates (t • p, 0)) i =
      PredictorJets.row (z i) (velocity s (fun j => p j) i) (acceleration h (fun j => p j) i) 0 t := by
    unfold gramRow PredictorJets.row
    apply Finset.sum_congr rfl
    intro k _
    simp [shift_ray, PredictorJets.term, PredictorJets.coeff]
  unfold equation projected
  apply congrArg
  funext j
  simp only [raw, Matrix.mulVec, dotProduct, coordinate, row]

end QatlibOpenQuestions.MUB6.SeedAtlas.PhysicalNormalMap
