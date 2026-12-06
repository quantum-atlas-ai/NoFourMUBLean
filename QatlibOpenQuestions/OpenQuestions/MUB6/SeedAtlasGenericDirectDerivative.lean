module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasDirectNormalDerivative
import Mathlib.Tactic.NormNum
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
theorem generic_packed_difference (m : ExactCenterGram.H6) (w : Matrix (Fin 21) (Fin 30) ℝ)
    (physical : ∀ i k, ‖m i k‖ = 1)
    (op : ∀ x, length (w*ᵥx) ≤ (7/5:ℝ)*length x) (a u : Phase) :
    let z (p : P) (k : Fin 6) := m (rows p).1 k * star (m (rows p).2 k)
    length (w *ᵥ pack (fun p => rowDerivative z a u p-rowDerivative z 0 u p)) ≤
      (49/10:ℝ)*Real.sqrt (energy a)*Real.sqrt (energy u) := by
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
    (7/5:ℝ)*length (pack out) ≤ (7/5)*((7/2)*Real.sqrt (energy a)*Real.sqrt (energy u)) :=
      mul_le_mul_of_nonneg_left q (by norm_num)
    _ = _ := by ring

private theorem pack_sub_generic (x y : P→ℂ) : pack (fun i => x i-y i) = pack x-pack y := by
  funext i
  cases hi : isImag i <;> simp [pack,hi]

/-- The actual map differs from the identity at each normal derivative by at most
49/10 times the source frame bound and the flattened phase displacement. -/
theorem generic_normalized_derivative (m : H6) (w : Matrix (Fin 21) (Fin 30) ℝ)
    (physical : ∀ i k, ‖m i k‖ = 1) (left : w*normalJac m=1)
    (op : ∀ x, length (w*ᵥx) ≤ (7/5:ℝ)*length x)
    (u : Fin 4 → Phase) (b : Fin 4 → Fin 4 → Phase) (p : Parameters) (y : Normal) :
    let g := equation w (centerProducts m) (rawSlopes u) (rawCurvatures b) (rawNormals normalColumn)
    ‖ContinuousLinearMap.id ℝ Normal - fderiv ℝ g (p,y) ∘L ContinuousLinearMap.inr ℝ Parameters Normal‖ ≤
      (49/10:ℝ)*‖flatten (displacement u b normalColumn p y)‖*(NormalBasis.frameBound:ℝ) := by
  intro g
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
  have source := generic_packed_difference m w physical op A V
  have fl (a : Phase) : Real.sqrt (energy a) = ‖flatten a‖ := by
    rw [← HessianWeights.flat_energy,Real.sqrt_sq (norm_nonneg _)]
  rw [fl,fl] at source
  refine source.trans ?_
  calc
    (49/10:ℝ)*‖flatten A‖*‖flatten V‖ ≤ (49/10)*‖flatten A‖*((NormalBasis.frameBound:ℝ)*‖s‖) :=
      mul_le_mul_of_nonneg_left bound (mul_nonneg (by norm_num) (norm_nonneg _))
    _ = _ := by ring

#print axioms generic_normalized_derivative
run_cmd do
  for n in [``generic_packed_difference,``generic_normalized_derivative] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected axiom {a}"
end QatlibOpenQuestions.MUB6.SeedAtlas.DirectDifference
