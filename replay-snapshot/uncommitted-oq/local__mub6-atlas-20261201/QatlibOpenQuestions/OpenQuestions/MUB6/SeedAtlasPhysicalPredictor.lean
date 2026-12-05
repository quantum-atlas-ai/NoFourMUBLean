module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPhysicalNormalMap
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasProjectedPredictor
import Mathlib.Tactic.Ring

/-!
# The quadratic Taylor curve is the restriction of the joint physical normal equation to a parameter ray
oq_supports: mub6
-/

@[expose] public section

open Matrix Metric Set
namespace QatlibOpenQuestions.MUB6.SeedAtlas.PhysicalNormalMap

open StoredJacobian ProjectedPredictor

theorem shift_on_ray (s : Slope) (h : Curvature) (d : Normals) (u : Parameters) (t : ℝ)
    (p : P) (k : Fin 6) : shift s h d (coordinates (t • u,0)) p k =
      t*velocity s (fun j => u j) p k+t^2*acceleration h (fun j => u j) p k/2 := by
  have linear : (∑ j, s p k j*(t*u j)) = t*(∑ j, s p k j*u j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have quad : (∑ j, ∑ l, h p k j l*(t*u j)*(t*u l)) =
      t^2*(∑ j, ∑ l, h p k j l*u j*u l) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  change (∑ j, s p k j*(t*u j))+(∑ j, ∑ l, h p k j l*(t*u j)*(t*u l))/2+
    (∑ j, d p k j*0)=_
  rw [linear,quad]
  simp [velocity,acceleration]

theorem row_on_ray (z : Coefficients) (s : Slope) (h : Curvature) (d : Normals) (u : Parameters)
    (t : ℝ) (p : P) : gramRow z s h d (coordinates (t • u,0)) p =
    PredictorJets.row (z p) (velocity s (fun j => u j) p) (acceleration h (fun j => u j) p) 0 t := by
  unfold gramRow PredictorJets.row
  apply Finset.sum_congr rfl
  intro k _
  rw [shift_on_ray]
  simp only [PredictorJets.term,PredictorJets.coeff,Matrix.cons_val_zero,Polynomial.eval_one,mul_one,
    Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]
  congr 2
  ring

theorem equation_on_ray (w : Matrix (Fin 21) (Fin 30) ℝ) (z : Coefficients) (s : Slope) (h : Curvature)
    (d : Normals) (u : Parameters) (t : ℝ) : equation w z s h d (t • u,0) =
      projected w z (velocity s (fun j => u j)) (acceleration h (fun j => u j)) 0 t := by
  unfold equation projected
  apply congrArg _
  funext i
  rw [raw,Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  simp only [row_on_ray,coordinate]

/-- Vanishing first and second projected derivatives and bounded higher derivatives now refer to the source normal equation. -/
theorem physical_residual_on_ray (w : Matrix (Fin 21) (Fin 30) ℝ) (z : Coefficients) (s : Slope) (h : Curvature)
    (d : Normals) (u : Parameters) (r t3 t4 l5 : ℝ)
    (zero : ∀ n : Fin 3, projected w z (velocity s (fun j => u j)) (acceleration h (fun j => u j))
      (Fin.castLT n (by omega)) 0=0)
    (h3 : ‖projected w z (velocity s (fun j => u j)) (acceleration h (fun j => u j)) 3 0‖≤t3)
    (h4 : ‖projected w z (velocity s (fun j => u j)) (acceleration h (fun j => u j)) 4 0‖≤t4)
    (h5 : ∀ t∈Icc 0 r, ‖projected w z (velocity s (fun j => u j)) (acceleration h (fun j => u j)) 5 t‖≤l5) :
    ∀ t∈Icc 0 r, ‖equation w z s h d (t • u,0)‖≤t3*t^3/6+t4*t^4/24+l5*t^5/120 := by
  intro t ht
  rw [equation_on_ray]
  exact true_predictor_remainder _ _ _ _ _ _ _ _ (zero 0) (zero 1) (zero 2) h3 h4 h5 t ht

end QatlibOpenQuestions.MUB6.SeedAtlas.PhysicalNormalMap
