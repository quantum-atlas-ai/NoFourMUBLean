module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPhysicalPredictor

/-!
# Directional evaluation of the true Fréchet normal derivative on the full predictor tube
oq_supports: mub6
-/

@[expose] public section

open Metric Matrix
open scoped ContDiff
namespace QatlibOpenQuestions.MUB6.SeedAtlas.PhysicalNormalMap

open StoredJacobian ProjectedPredictor

def normalSpeed (d : Normals) (v : Normal) : Directions :=
  fun i k => ∑ j, d i k j*v j

noncomputable def shiftedWeights (z : Coefficients) (s : Slope) (h : Curvature) (d : Normals)
    (p : Parameters) (y : Normal) : Coefficients :=
  fun i k => z i k*Complex.exp (Complex.I*(shift s h d (coordinates (p,y)) i k:ℂ))

theorem shift_on_normal_ray (s : Slope) (h : Curvature) (d : Normals)
    (p : Parameters) (y v : Normal) (t : ℝ) (i : P) (k : Fin 6) :
    shift s h d (coordinates (p,y+t • v)) i k=
      shift s h d (coordinates (p,y)) i k+t*normalSpeed d v i k := by
  have lin : (∑ j, d i k j*(y j+t*v j))=(∑ j, d i k j*y j)+t*∑ j, d i k j*v j := by
    simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  change _ + (∑ j, d i k j*(y j+t*v j))=(_+(∑ j, d i k j*y j))+t*∑ j, d i k j*v j
  rw [lin,add_assoc]

theorem row_on_normal_ray (z : Coefficients) (s : Slope) (h : Curvature) (d : Normals)
    (p : Parameters) (y v : Normal) (t : ℝ) (i : P) :
    gramRow z s h d (coordinates (p,y+t • v)) i =
      PredictorJets.row (shiftedWeights z s h d p y i) (normalSpeed d v i) (fun _ => 0) 0 t := by
  unfold gramRow PredictorJets.row
  apply Finset.sum_congr rfl
  intro k _
  rw [shift_on_normal_ray]
  simp only [PredictorJets.term,PredictorJets.coeff,Matrix.cons_val_zero,Polynomial.eval_one,
    shiftedWeights,Complex.ofReal_zero,zero_mul,zero_div,add_zero,mul_one,Complex.ofReal_add,Complex.ofReal_mul,
    mul_add,Complex.exp_add,mul_assoc]
  ring

theorem equation_on_normal_ray (w : Matrix (Fin 21) (Fin 30) ℝ) (z : Coefficients) (s : Slope)
    (h : Curvature) (d : Normals) (p : Parameters) (y v : Normal) (t : ℝ) :
    equation w z s h d (p,y+t • v) = projected w (shiftedWeights z s h d p y) (normalSpeed d v) 0 0 t := by
  unfold equation projected
  apply congrArg _
  funext j
  rw [raw,Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  simp only [row_on_normal_ray,coordinate,Pi.zero_apply]

theorem normal_derivative (w : Matrix (Fin 21) (Fin 30) ℝ) (z : Coefficients) (s : Slope)
    (h : Curvature) (d : Normals) (p : Parameters) (y v : Normal) :
    (fderiv ℝ (equation w z s h d) (p,y) ∘L ContinuousLinearMap.inr ℝ Parameters Normal) v =
      projected w (shiftedWeights z s h d p y) (normalSpeed d v) 0 1 0 := by
  let e:=equation w z s h d
  have path : HasDerivAt (fun t : ℝ => (p,y+t • v)) (0,v) 0 := by
    have hv := ((hasDerivAt_id (0:ℝ)).smul_const v).const_add y
    simpa using (hasDerivAt_const (0:ℝ) p).prodMk hv
  have hd := (joint_smooth w z s h d).differentiable (show (ω:ℕ∞ω)≠0 by decide) (p,y)
  have point : HasDerivAt (fun t : ℝ => e (p,y+t • v)) (fderiv ℝ e (p,y) (0,v)) 0 := by
    have hbase : (p,y+(0:ℝ) • v)=(p,y) := by simp
    convert hd.hasFDerivAt.comp_hasDerivAt 0 path using 1
  have rewrite_ray : (fun t : ℝ => e (p,y+t • v)) =
      projected w (shiftedWeights z s h d p y) (normalSpeed d v) 0 0 := funext (equation_on_normal_ray _ _ _ _ _ _ _ _)
  rw [rewrite_ray] at point
  exact point.unique (projected_deriv _ _ _ _ 0 0)

theorem normal_op_bound (w : Matrix (Fin 21) (Fin 30) ℝ) (z : Coefficients) (s : Slope)
    (h : Curvature) (d : Normals) (p : Parameters) (y : Normal) (q : ℝ) (hq : 0≤q)
    (bound : ∀ v : Normal, ‖v-projected w (shiftedWeights z s h d p y) (normalSpeed d v) 0 1 0‖≤q*‖v‖) :
    ‖ContinuousLinearMap.id ℝ Normal-fderiv ℝ (equation w z s h d) (p,y) ∘L
      ContinuousLinearMap.inr ℝ Parameters Normal‖ ≤ q := by
  apply ContinuousLinearMap.opNorm_le_bound _ hq
  intro v
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,normal_derivative]
  exact bound v

end QatlibOpenQuestions.MUB6.SeedAtlas.PhysicalNormalMap
