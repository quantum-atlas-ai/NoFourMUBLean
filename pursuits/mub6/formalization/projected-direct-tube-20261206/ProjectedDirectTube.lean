module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasDirectNormalDerivative
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true

open Matrix Metric
namespace QatlibOpenQuestions.MUB6.SeedAtlas.DirectDifference

open StoredJacobian GramVariation PhysicalNormalMap PublishedProjection ProjectedGram
open ExactCenterGram (H6 pack pack_length normalJac)
open NormalGram.Seed0 (length)
open NormalBasis (Cell frame normalColumn)
open ProjectedPredictor (Normal)
open MatchedPhaseError (flatten)

theorem raw_difference_bound {m : ℕ} (centre : ExactCenterGram.H6)
    (w : Matrix (Fin 21) (Fin 30) ℝ) (D : Matrix (Fin m) (Fin 21) ℝ)
    (physical : ∀ i k, ‖centre i k‖ = 1)
    (cw : ℝ) (cwNonneg : 0 ≤ cw)
    (op : ∀ x, length ((D*w)*ᵥx) ≤ cw*length x) (a u : Phase) :
    let z (p : P) (k : Fin 6) := centre (rows p).1 k * star (centre (rows p).2 k)
    length ((D*w) *ᵥ pack (fun p => rowDerivative z a u p-rowDerivative z 0 u p)) ≤
      (cw*(7/2))*Real.sqrt (energy a)*Real.sqrt (energy u) := by
  intro z
  have hz (p k) : ‖z p k‖ ≤ 1001/1000 := by
    norm_num [z,physical]
  let out (p : P) := rowDerivative z a u p-rowDerivative z 0 u p
  have bound := op (pack out)
  have q : length (pack out) ≤ (7/2:ℝ)*Real.sqrt (energy a)*Real.sqrt (energy u) := by
    rw [pack_length]
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))).mp
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),mul_pow,mul_pow,
      Real.sq_sqrt (energy_nonneg a),Real.sq_sqrt (energy_nonneg u)]
    exact squared_derivative_difference hz a u
  apply bound.trans
  calc
    cw*length (pack out) ≤ cw*((7/2)*Real.sqrt (energy a)*Real.sqrt (energy u)) :=
      mul_le_mul_of_nonneg_left q cwNonneg
    _ = _ := by ring

private theorem pack_sub_projected (x y : P→ℂ) :
    pack (fun i => x i-y i) = pack x-pack y := by
  funext i
  cases hi : isImag i <;> simp [pack,hi]

/-- Projection of the generic direct normal derivative through an explicit
real matrix `D`, using the independent operator bound for `D*w`. -/
theorem projected_direct_tube {m : ℕ} (centre : H6)
    (w : Matrix (Fin 21) (Fin 30) ℝ) (D : Matrix (Fin m) (Fin 21) ℝ)
    (C : Normal →L[ℝ] EuclideanSpace ℝ (Fin m))
    (physical : ∀ i k, ‖centre i k‖ = 1) (left : w*normalJac centre=1)
    (cw : ℝ) (cwNonneg : 0 ≤ cw)
    (op : ∀ x, length ((D*w)*ᵥx) ≤ cw*length x)
    (hC : ∀ s : Normal, C s =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm
        (D *ᵥ fun i => s i))
    (u : Fin 4 → Phase) (b : Fin 4 → Fin 4 → Phase) (p : Parameters) (y : Normal) :
    let g := equation w (centerProducts centre) (rawSlopes u) (rawCurvatures b)
      (rawNormals normalColumn)
    ‖C.comp (ContinuousLinearMap.id ℝ Normal -
      fderiv ℝ g (p,y) ∘L ContinuousLinearMap.inr ℝ Parameters Normal)‖ ≤
      (cw*(7/2))*‖flatten (displacement u b normalColumn p y)‖*
      (NormalBasis.frameBound:ℝ) := by
  intro g
  let A := displacement u b normalColumn p y
  have fr : 0 ≤ (NormalBasis.frameBound:ℝ) := by
    norm_num [NormalBasis.frameBound]
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (mul_nonneg cwNonneg (by norm_num)) (norm_nonneg _)) fr)
  intro s
  let V := normalLift normalColumn s
  let lift := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 21 => ℝ)).symm
  let liftm := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm
  let z := centerProducts centre
  let rowA := rowDerivative z A V
  let row0 := rowDerivative z 0 V
  have centreAction : lift (w *ᵥ pack row0) = s := by
    change lift (w *ᵥ pack (rowDerivative (centerProducts centre) 0
      (normalLift normalColumn s))) = s
    rw [physical_center_action,Matrix.mulVec_mulVec,left,Matrix.one_mulVec]
    rfl
  have centreReadout : C s = liftm ((D*w) *ᵥ pack row0) := by
    rw [hC]
    have coordinates : (fun i => s i) = w *ᵥ pack row0 := by
      rw [← centreAction]
      funext i
      rfl
    rw [coordinates,← Matrix.mulVec_mulVec]
  have da : (fderiv ℝ g (p,y) ∘L
      ContinuousLinearMap.inr ℝ Parameters Normal) s =
      lift (w *ᵥ pack rowA) :=
    derivative_apply w z u b normalColumn p y s
  have derivative : C (lift (w *ᵥ pack rowA)) =
      liftm ((D*w) *ᵥ pack rowA) := by
    rw [hC]
    have coordinates : (fun i => lift (w *ᵥ pack rowA) i) = w *ᵥ pack rowA := by
      funext i
      rfl
    rw [coordinates,← Matrix.mulVec_mulVec]
  rw [ContinuousLinearMap.comp_apply,_root_.sub_apply,ContinuousLinearMap.id_apply,da,map_sub,
    derivative,centreReadout,norm_sub_rev]
  have diff : liftm ((D*w) *ᵥ pack rowA)-liftm ((D*w) *ᵥ pack row0) =
      liftm ((D*w) *ᵥ pack (fun i => rowA i-row0 i)) := by
    rw [pack_sub_projected,Matrix.mulVec_sub,map_sub]
  rw [diff]
  have liftmlen (x : Fin m → ℝ) : ‖liftm x‖ = length x := by
    rw [← Real.sqrt_sq (norm_nonneg (liftm x)),EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [liftmlen]
  have bound : ‖flatten V‖ ≤ (NormalBasis.frameBound:ℝ)*‖s‖ :=
    MatchedPhaseError.normal_bound s
  have source := raw_difference_bound centre w D physical cw cwNonneg op A V
  have fl (a : Phase) : Real.sqrt (energy a) = ‖flatten a‖ := by
    rw [← HessianWeights.flat_energy,Real.sqrt_sq (norm_nonneg _)]
  rw [fl,fl] at source
  refine source.trans ?_
  calc
    (cw*(7/2))*‖flatten A‖*‖flatten V‖ ≤
        (cw*(7/2))*‖flatten A‖*((NormalBasis.frameBound:ℝ)*‖s‖) :=
      mul_le_mul_of_nonneg_left bound
        (mul_nonneg (mul_nonneg cwNonneg (by norm_num)) (norm_nonneg _))
    _ = _ := by ring

#print axioms projected_direct_tube
run_cmd do
  for n in [``raw_difference_bound,``projected_direct_tube] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do
        throwError "unexpected axiom {a}"

end QatlibOpenQuestions.MUB6.SeedAtlas.DirectDifference
