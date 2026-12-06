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
theorem packed_difference_general (m : ExactCenterGram.H6) (w : Matrix (Fin 21) (Fin 30) ℝ)
    (physical : ∀ i k, ‖m i k‖ = 1)
    (wBound : ℝ) (wNonneg : 0 ≤ wBound)
    (op : ∀ x, length (w*ᵥx) ≤ wBound*length x) (a u : Phase) :
    let z (p : P) (k : Fin 6) := m (rows p).1 k * star (m (rows p).2 k)
    length (w *ᵥ pack (fun p => rowDerivative z a u p-rowDerivative z 0 u p)) ≤
      (wBound*(7/2))*Real.sqrt (energy a)*Real.sqrt (energy u) := by
  let z (p : P) (k : Fin 6) := m (rows p).1 k * star (m (rows p).2 k)
  have hz (p k) : ‖z p k‖ ≤ 1001/1000 := by
    norm_num [z,physical]
  let out (p : P) := rowDerivative z a u p-rowDerivative z 0 u p
  have b := op (pack out)
  have q : length (pack out) ≤ (7/2:ℝ)*Real.sqrt (energy a)*Real.sqrt (energy u) := by
    rw [pack_length]
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))).mp
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),mul_pow,mul_pow,
      Real.sq_sqrt (energy_nonneg a),Real.sq_sqrt (energy_nonneg u)]
    exact squared_derivative_difference hz a u
  apply b.trans
  calc
    wBound*length (pack out) ≤ wBound*((7/2)*Real.sqrt (energy a)*Real.sqrt (energy u)) :=
      mul_le_mul_of_nonneg_left q wNonneg
    _ = _ := by ring

private theorem pack_sub_generic (x y : P→ℂ) : pack (fun i => x i-y i) = pack x-pack y := by
  funext i
  cases hi : isImag i <;> simp [pack,hi]

/-- The actual map differs from the identity at each normal derivative by at most
(7/2)*wBound times the source frame bound and the flattened phase displacement. -/
theorem normalized_derivative_general (m : H6) (w : Matrix (Fin 21) (Fin 30) ℝ)
    (physical : ∀ i k, ‖m i k‖ = 1) (left : w*normalJac m=1)
    (wBound : ℝ) (wNonneg : 0 ≤ wBound)
    (op : ∀ x, length (w*ᵥx) ≤ wBound*length x)
    (u : Fin 4 → Phase) (b : Fin 4 → Fin 4 → Phase) (p : Parameters) (y : Normal) :
    let g := equation w (centerProducts m) (rawSlopes u) (rawCurvatures b) (rawNormals normalColumn)
    ‖ContinuousLinearMap.id ℝ Normal - fderiv ℝ g (p,y) ∘L ContinuousLinearMap.inr ℝ Parameters Normal‖ ≤
      (wBound*(7/2))*‖flatten (displacement u b normalColumn p y)‖*(NormalBasis.frameBound:ℝ) := by
  intro g
  let A := displacement u b normalColumn p y
  have fr : 0≤(NormalBasis.frameBound:ℝ) := by norm_num [NormalBasis.frameBound]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg (mul_nonneg wNonneg (by norm_num)) (norm_nonneg _)) fr)
  intro s
  let V := normalLift normalColumn s
  let lift := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 21 => ℝ)).symm
  let z := centerProducts m
  let rowA := rowDerivative z A V
  let row0 := rowDerivative z 0 V
  have centre : lift (w *ᵥ pack row0) = s := by
    change lift (w *ᵥ pack (rowDerivative (centerProducts m) 0 (normalLift normalColumn s)))=s
    rw [physical_center_action,Matrix.mulVec_mulVec]
    rw [left,Matrix.one_mulVec]
    rfl
  have da : (fderiv ℝ g (p,y) ∘L ContinuousLinearMap.inr ℝ Parameters Normal) s =
      lift (w *ᵥ pack rowA) := derivative_apply w z u b normalColumn p y s
  rw [_root_.sub_apply,ContinuousLinearMap.id_apply,da,norm_sub_rev]
  have diff : lift (w *ᵥ pack rowA)-s = lift (w *ᵥ pack (fun i => rowA i-row0 i)) := by
    rw [pack_sub_generic,Matrix.mulVec_sub,map_sub,centre]
  rw [diff]
  have liftlen (x : Fin 21 → ℝ) : ‖lift x‖=length x := by
    rw [← Real.sqrt_sq (norm_nonneg (lift x)),EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [liftlen]
  have bound : ‖flatten V‖≤(NormalBasis.frameBound:ℝ)*‖s‖ := MatchedPhaseError.normal_bound s
  have source := packed_difference_general m w physical wBound wNonneg op A V
  have fl (a : Phase) : Real.sqrt (energy a) = ‖flatten a‖ := by
    rw [← HessianWeights.flat_energy,Real.sqrt_sq (norm_nonneg _)]
  rw [fl,fl] at source
  refine source.trans ?_
  calc
    (wBound*(7/2))*‖flatten A‖*‖flatten V‖ ≤ (wBound*(7/2))*‖flatten A‖*((NormalBasis.frameBound:ℝ)*‖s‖) :=
      mul_le_mul_of_nonneg_left bound (mul_nonneg (mul_nonneg wNonneg (by norm_num)) (norm_nonneg _))
    _ = _ := by ring

/-- The whole physical tube is bounded by the same released tangent, curvature,
and normal error budgets, without requiring seed-specific Taylor coefficients. -/
theorem generic_displacement_bound
    (u : Fin 4 → Phase) (b : Fin 4 → Fin 4 → Phase) (p : Parameters) (z : Normal)
    (A B x τ : ℝ)
    (ht : ‖flatten (MatchedPhaseError.tangent u p)‖ ≤ A)
    (hq : ‖flatten (MatchedPhaseError.quadratic b p)‖ ≤ B)
    (hx : (NormalBasis.frameBound:ℝ) ≤ x) (hτ : ‖z‖ ≤ τ) :
    ‖flatten (displacement u b normalColumn p z)‖ ≤ A+B/2+x*τ := by
  let U := MatchedPhaseError.tangent u p
  let H := MatchedPhaseError.quadratic b p
  let X := normalLift normalColumn z
  have split : displacement u b normalColumn p z = U + (1/2:ℝ) • H + X := by
    unfold displacement ProjectedGram.phaseAt
    rw [zero_add]
    rfl
  have third := MatchedPhaseError.normal_bound z
  have fr : 0 ≤ (NormalBasis.frameBound:ℝ) := by norm_num [NormalBasis.frameBound]
  have three : ‖flatten X‖ ≤ x*τ :=
    third.trans (mul_le_mul hx hτ (norm_nonneg _) (fr.trans hx))
  have two : ‖(1/2:ℝ) • flatten H‖ ≤ B/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
    have h : ‖flatten H‖≤B := hq
    linarith only [h]
  rw [split,map_add,map_add,map_smul]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ht two)) three)

/-- Analytic derivative bound with independently provided rational scalar budgets. -/
theorem direct_tube_bound (m : H6) (w : Matrix (Fin 21) (Fin 30) ℝ)
    (physical : ∀ i k, ‖m i k‖ = 1) (left : w*normalJac m=1)
    (wBound : ℝ) (wNonneg : 0≤wBound)
    (op : ∀ y, length (w*ᵥy) ≤ wBound*length y)
    (u : Fin 4 → Phase) (b : Fin 4 → Fin 4 → Phase) (p : Parameters) (z : Normal)
    (A B x τ : ℝ) (ht : ‖flatten (MatchedPhaseError.tangent u p)‖ ≤ A)
    (hq : ‖flatten (MatchedPhaseError.quadratic b p)‖ ≤ B)
    (hx : (NormalBasis.frameBound:ℝ)≤x) (hτ : ‖z‖≤τ) :
    let g := equation w (centerProducts m) (rawSlopes u) (rawCurvatures b) (rawNormals normalColumn)
    ‖ContinuousLinearMap.id ℝ Normal - fderiv ℝ g (p,z) ∘L ContinuousLinearMap.inr ℝ Parameters Normal‖ ≤
      (wBound*(7/2))*x*(A+B/2+x*τ) := by
  intro g
  have d := generic_displacement_bound u b p z A B x τ ht hq hx hτ
  have f : 0≤(NormalBasis.frameBound:ℝ) := by norm_num [NormalBasis.frameBound]
  have hD : 0≤A+B/2+x*τ := (norm_nonneg _).trans d
  have bound := normalized_derivative_general m w physical left wBound wNonneg op u b p z
  change ‖ContinuousLinearMap.id ℝ Normal - fderiv ℝ g (p,z) ∘L ContinuousLinearMap.inr ℝ Parameters Normal‖ ≤ _ at bound
  refine bound.trans ?_
  calc
    _ ≤ (wBound*(7/2))*(A+B/2+x*τ)*x := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left d (mul_nonneg wNonneg (by norm_num))) hx f
        (mul_nonneg (mul_nonneg wNonneg (by norm_num)) hD)
    _ = _ := by ring

#print axioms normalized_derivative_general
run_cmd do
  for n in [``packed_difference_general,``normalized_derivative_general,``generic_displacement_bound,``direct_tube_bound] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected axiom {a}"
end QatlibOpenQuestions.MUB6.SeedAtlas.DirectDifference
