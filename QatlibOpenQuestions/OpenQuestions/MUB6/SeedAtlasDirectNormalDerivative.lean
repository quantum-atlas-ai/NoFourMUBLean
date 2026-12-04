module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasDirectDerivativeVariation
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPhysicalHessianVariation
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPublishedProjection
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstTangent
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The actual Fréchet normal derivative for the published raw projection
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

open Matrix
open scoped ContDiff
namespace QatlibOpenQuestions.MUB6.SeedAtlas.DirectDifference

open StoredJacobian GramVariation PhysicalNormalMap PublishedProjection ProjectedGram
open ExactCenterGram (pack)
open ProjectedPredictor (Normal)

noncomputable def displacement (u : Fin 4 → Phase) (h : Fin 4 → Fin 4 → Phase) (d : Fin 21 → Phase)
    (p : Parameters) (y : Normal) : Phase := phaseAt 0 u h d (coordinates (p,y))

noncomputable def normalLift (d : Fin 21 → Phase) (v : Normal) : Phase := ∑ j, (v j) • d j

private theorem lift_delta (d : Fin 21 → Phase) (v : Normal) (i : P) (k : Fin 6) :
    delta (normalLift d v) i k = ∑ j, rawNormals d i k j * v j := by
  change rowLinear i k (∑ j, (v j) • d j) = _
  simp only [map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  change v j * rowDiff (d j) i k = rowDiff (d j) i k * v j
  exact mul_comm _ _

private theorem displacement_delta (u : Fin 4 → Phase) (h : Fin 4 → Fin 4 → Phase)
    (d : Fin 21 → Phase) (p : Parameters) (y : Normal) (i : P) (k : Fin 6) :
    delta (displacement u h d p y) i k =
      shift (rawSlopes u) (rawCurvatures h) (rawNormals d) (coordinates (p,y)) i k := by
  have zero : rowDiff (0:Phase) i k=0 := sub_self 0
  change rowDiff (phaseAt 0 u h d (coordinates (p,y))) i k = _
  simpa only [zero,zero_add] using phase_delta (0:Phase) u h d (coordinates (p,y)) i k

private theorem shift_normal (u : Fin 4 → Phase) (h : Fin 4 → Fin 4 → Phase)
    (d : Fin 21 → Phase) (p : Parameters) (y v : Normal) (t : ℝ) (i : P) (k : Fin 6) :
    shift (rawSlopes u) (rawCurvatures h) (rawNormals d) (coordinates (p,y+t • v)) i k =
      delta (displacement u h d p y) i k+t*delta (normalLift d v) i k := by
  rw [displacement_delta,lift_delta]
  change _ + (∑ j, rawNormals d i k j*(y j+t*v j)) =
    (_+(∑ j, rawNormals d i k j*y j))+t*∑ j, rawNormals d i k j*v j
  have exchange (j) : rawNormals d i k j*(t*v j) = t*(rawNormals d i k j*v j) := by ring
  simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum,add_assoc,exchange]
  rfl

private theorem physical_row_path (z : P → Fin 6 → ℂ) (u : Fin 4 → Phase) (h : Fin 4 → Fin 4 → Phase)
    (d : Fin 21 → Phase) (p : Parameters) (y v : Normal) (i : P) :
    HasDerivAt (fun t : ℝ => gramRow z (rawSlopes u) (rawCurvatures h) (rawNormals d) (coordinates (p,y+t • v)) i)
      (rowDerivative z (displacement u h d p y) (normalLift d v) i) 0 := by
  simpa only [gramRow,shift_normal,Complex.ofReal_add,Complex.ofReal_mul] using
    hasDerivAt_row z (displacement u h d p y) (normalLift d v) i

/-- Evaluation of the genuine normal Fréchet derivative as the 21 by 30 real projection
of the fifteen differentiated physical row sums. -/
theorem derivative_apply (w : Matrix (Fin 21) (Fin 30) ℝ) (z : P→Fin 6→ℂ)
    (u : Fin 4 → Phase) (h : Fin 4 → Fin 4 → Phase) (d : Fin 21 → Phase)
    (p : Parameters) (y v : Normal) :
    (fderiv ℝ (equation w z (rawSlopes u) (rawCurvatures h) (rawNormals d)) (p,y) ∘L
      ContinuousLinearMap.inr ℝ Parameters Normal) v =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 21 => ℝ)).symm
        (w *ᵥ pack (rowDerivative z (displacement u h d p y) (normalLift d v))) := by
  let e := equation w z (rawSlopes u) (rawCurvatures h) (rawNormals d)
  let out := rowDerivative z (displacement u h d p y) (normalLift d v)
  have path : HasDerivAt (fun t : ℝ => (p,y+t • v)) (0,v) 0 := by
    simpa using (hasDerivAt_const (0:ℝ) p).prodMk (((hasDerivAt_id (0:ℝ)).smul_const v).const_add y)
  have smooth := (joint_smooth w z (rawSlopes u) (rawCurvatures h) (rawNormals d)).differentiable
    (show (ω:ℕ∞ω)≠0 by decide) (p,y)
  have byDiff : HasDerivAt (fun t : ℝ => e (p,y+t • v)) (fderiv ℝ e (p,y) (0,v)) 0 := by
    have sp : HasFDerivAt e (fderiv ℝ e (p,y)) (p,y+(0:ℝ) • v) := by
      simpa only [zero_smul,add_zero] using smooth.hasFDerivAt
    exact sp.comp_hasDerivAt 0 path
  have lifted : HasDerivAt (fun t : ℝ => raw w z (rawSlopes u) (rawCurvatures h)
      (rawNormals d) (coordinates (p,y+t • v))) (w *ᵥ pack out) 0 := by
    apply hasDerivAt_pi.mpr
    intro j
    unfold raw
    change HasDerivAt _ (∑ i, w j i*pack out i) 0
    apply HasDerivAt.fun_sum
    intro i _
    have part := physical_row_path z u h d p y v (rowIndex i)
    by_cases hi : isImag i=true
    · simpa only [pack,hi,ite_true,out,Function.comp_apply,Complex.imCLM_apply] using
        (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 part).const_mul (w j i)
    · simpa only [pack,hi,Bool.false_eq_true,ite_false,out,Function.comp_apply,Complex.reCLM_apply] using
        (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 part).const_mul (w j i)
  exact byDiff.unique <|
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 21 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 lifted

open ExactCenterGram (H6 component weighted)
open NormalBasis (Cell frame normalColumn)

noncomputable def centerProducts (m : H6) (i : P) (k : Fin 6) : ℂ :=
  m (rows i).1 k * star (m (rows i).2 k)

private theorem packed_center_action (m : H6) (a : Phase) :
    pack (rowDerivative (centerProducts m) 0 a) = FirstTangent.jac m *ᵥ (fun c : Cell => a c.1 c.2) := by
  funext i
  have dj : (FirstTangent.jac m *ᵥ (fun c : Cell => a c.1 c.2)) i =
      ∑ k, weighted m i k*(a (rows (rowIndex i)).1 k-a (rows (rowIndex i)).2 k) :=
    FirstTangent.jac_mul m (fun (c : Cell) (_ : Unit) => a c.1 c.2) i ()
  rw [dj]
  cases hi : isImag i <;>
    simp [pack,hi,rowDerivative,delta,weighted,component,centerProducts,Complex.mul_re,Complex.mul_im]

private theorem normal_lift_frame (v : Normal) :
    (fun c : Cell => normalLift normalColumn v c.1 c.2) = frame *ᵥ (fun j => v j) := by
  funext c
  simp only [normalLift,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,frame]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem physical_center_action (m : H6) (v : Normal) :
    pack (rowDerivative (centerProducts m) 0 (normalLift normalColumn v)) =
      ExactCenterGram.normalJac m *ᵥ (fun j => v j) := by
  rw [packed_center_action,normal_lift_frame,Matrix.mulVec_mulVec,FirstTangent.jac_frame]

open QatlibOpenQuestions.MUB6.SeedSide
open Metric Center.Seed0
open ForcedCompletion.Seed0 (actualH)
open NormalGram.Seed0 (canonicalLeft length)
open MatchedPhaseError (flatten)

private theorem pack_sub (x y : P→ℂ) : pack (fun i => x i-y i) = pack x-pack y := by
  funext i
  cases hi : isImag i <;> simp [pack,hi]

/-- The actual map differs from the identity at each normal derivative by at most
28/5 times the source frame bound and the flattened phase displacement. -/
theorem normalized_derivative (h v : Space)
    (hh : h ∈ closedBall (rationalPoint horizontalCenter) Center.Seed0.horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) Center.Seed0.vertical.ε)
    (u : Fin 4 → Phase) (b : Fin 4 → Fin 4 → Phase) (p : Parameters) (y : Normal) :
    let m := actualH h v
    let w := canonicalLeft (ExactCenterGram.normalJac m)
    let g := equation w (centerProducts m) (rawSlopes u) (rawCurvatures b) (rawNormals normalColumn)
    ‖ContinuousLinearMap.id ℝ Normal - fderiv ℝ g (p,y) ∘L ContinuousLinearMap.inr ℝ Parameters Normal‖ ≤
      (28/5:ℝ)*‖flatten (displacement u b normalColumn p y)‖*(NormalBasis.frameBound:ℝ) := by
  intro m w g
  let A := displacement u b normalColumn p y
  have fr : 0≤(NormalBasis.frameBound:ℝ) := by norm_num [NormalBasis.frameBound]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) fr)
  intro s
  let V := normalLift normalColumn s
  let lift := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 21 => ℝ)).symm
  let z := centerProducts m
  let rowA := rowDerivative z A V
  let row0 := rowDerivative z 0 V
  have centre : lift (w *ᵥ pack row0) = s := by
    change lift (w *ᵥ pack (rowDerivative (centerProducts m) 0 (normalLift normalColumn s)))=s
    rw [physical_center_action,Matrix.mulVec_mulVec]
    have inv : w*ExactCenterGram.normalJac m=1 := (ExactCenterGram.exact_center_gram _ _ hh hv).2.2
    rw [inv,Matrix.one_mulVec]
    rfl
  have da : (fderiv ℝ g (p,y) ∘L ContinuousLinearMap.inr ℝ Parameters Normal) s =
      lift (w *ᵥ pack rowA) := derivative_apply w z u b normalColumn p y s
  rw [_root_.sub_apply,ContinuousLinearMap.id_apply,da,norm_sub_rev]
  have diff : lift (w *ᵥ pack rowA)-s = lift (w *ᵥ pack (fun i => rowA i-row0 i)) := by
    rw [pack_sub,Matrix.mulVec_sub,map_sub,centre]
  rw [diff]
  have liftlen (x : Fin 21 → ℝ) : ‖lift x‖=length x := by
    rw [← Real.sqrt_sq (norm_nonneg (lift x)),EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [liftlen]
  have bound : ‖flatten V‖≤(NormalBasis.frameBound:ℝ)*‖s‖ := MatchedPhaseError.normal_bound s
  have source := physical_packed_difference h v hh hv A V
  have fl (a : Phase) : Real.sqrt (energy a) = ‖flatten a‖ := by
    rw [← HessianWeights.flat_energy,Real.sqrt_sq (norm_nonneg _)]
  rw [fl,fl] at source
  refine source.trans ?_
  calc
    (28/5:ℝ)*‖flatten A‖*‖flatten V‖ ≤ (28/5)*‖flatten A‖*((NormalBasis.frameBound:ℝ)*‖s‖) :=
      mul_le_mul_of_nonneg_left bound (mul_nonneg (by norm_num) (norm_nonneg _))
    _ = _ := by ring

end QatlibOpenQuestions.MUB6.SeedAtlas.DirectDifference
