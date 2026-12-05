import MUB6Joint.PilotBox.Cap2346Subdiv.Readback
import MUB6Joint.PilotBox.Cap2346Subdiv.Complete
import MUB6Joint.PilotBox.Cap2346Budget

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

namespace MUB6Joint.PilotBox.Cap2346Subdiv
open CapBoxRange CapBoxTree CapBoxQuadratic CapPolynomialPhase
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open QatlibOpenQuestions.MUB6.SeedAtlas
open MatchedChart (chart)
open GramContinuation (Phase)
open PhysicalNormalMap (Parameters)
open ProjectedPredictor (Normal)
open SourceChartCoordinates (quadraticColumn)
open NormalBasis (normalCombination)
open scoped BigOperators

private abbrev scale : ℝ := (capFit.scale : ℝ)
private abbrev capNumerator : ℤ := 5934328539502025
private abbrev capDenominator : ℤ := 8388608
private abbrev capNormal : Fin 4 → ℤ := ![-241826720, 86670096, -590541934, 859179761]
private abbrev sqLimit : ℤ := 5516983947117199890090049297741113061027460839860967833600

/-- The original cap directions in unit sphere coordinates. -/
def hits (x : Parameters) : Prop :=
  (capNumerator : ℝ) ≤ (∑ j, (capNormal j : ℝ) * x j) * (capDenominator : ℝ)

private def cube : Box := ![⟨-4294967296, 4294967296⟩, ⟨-4294967296, 4294967296⟩,
  ⟨-4294967296, 4294967296⟩, ⟨-4294967296, 4294967296⟩]

private theorem cube_edge (i : Fin 4) : (cube i).lo = -capFit.scale ∧ (cube i).hi = capFit.scale :=
  (by decide +kernel : ∀ i, (cube i).lo = -capFit.scale ∧ (cube i).hi = capFit.scale) i

private theorem scale_pos : 0 < scale := by
  change (0 : ℝ) < 4294967296
  norm_num

private abbrev u := TangentControl2346.phaseFrame
private abbrev h := quadraticColumn QuadraticFrameNorm.columns2346
private abbrev r : ℝ := (Group00.seed2346.radius : ℝ)

/-- The actual tangent and quadratic phase coefficients satisfy the norm
budget on the original cap in the target's normalized coordinates. -/
theorem predictor_norm (x : Parameters) (unit : ‖x‖ = 1) (hit : hits x) :
    ‖targetRead (chart storedPhase u h (r • x) 0) + targetOffset Real.pi‖ ≤ (15 / 16 : ℝ) := by
  let P := targetRead (chart storedPhase u h (r • x) 0) + targetOffset Real.pi
  let c := constant targetRead storedPhase (targetOffset Real.pi)
  let l := linear targetRead r u
  let q := second targetRead r h
  let y : Fin 4 → ℝ := fun i => scale * x i
  have unitSq : (∑ j, (x j)^2) = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, unit, one_pow]
  have inCube : inside cube y := by
    intro i
    have component : (x i)^2 ≤ 1 :=
      (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)).trans_eq unitSq
    have absx : |x i| ≤ 1 :=
      (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by simpa only [sq_abs, one_pow] using component)
    obtain ⟨lo,hi⟩ := abs_le.mp absx
    rw [Range.Mem, (cube_edge i).1, (cube_edge i).2, Int.cast_neg]
    exact ⟨by simpa only [y,mul_neg,mul_one] using mul_le_mul_of_nonneg_left lo scale_pos.le,
      by simpa only [y,mul_one] using mul_le_mul_of_nonneg_left hi scale_pos.le⟩
  have unitScaled : (∑ j, y j * y j) = scale * scale := by
    calc
      _ = (scale*scale) * ∑ j, (x j)^2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by unfold y; ring
      _ = _ := by rw [unitSq,mul_one]
  have hitScaled : (capNumerator : ℝ)*scale ≤ (∑ j, (capNormal j : ℝ)*y j)*(capDenominator : ℝ) := by
    have readout : (∑ j, (capNormal j : ℝ)*y j) = (∑ j, (capNormal j : ℝ)*x j)*scale := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by unfold y; ring
    rw [readout]
    have b := mul_le_mul_of_nonneg_right hit scale_pos.le
    simpa only [mul_right_comm] using b
  have cert := checked_cap capFit capNormal capNumerator capDenominator sqLimit
    (by decide +kernel) (fun i => scale*c i) (fun i j => scale*l i j) (fun i j => scale*q i j)
    constant_real linear_real second_real cube originalCapTree originalCapCheck y inCube unitScaled hitScaled
  have ident (i : Fin 4) : eval scale (fun j => scale * c j) (fun j k => scale * l j k)
      (fun j k => scale * q j k) y i = scale^3 * P i := by
    rw [scaled_eval]
    exact congrArg (fun z => scale^3*z) (evaluate targetRead storedPhase (targetOffset Real.pi) u h r x i).symm
  simp_rw [ident] at cert
  have sumEq : (∑ j, scale^3 * P j * (scale^3 * P j)) = scale^6 * ‖P‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have limitEq : (sqLimit : ℝ) = scale^6 * (15/16 : ℝ)^2 := by
    change (5516983947117199890090049297741113061027460839860967833600 : ℝ) =
      (4294967296 : ℝ)^6 * (15/16 : ℝ)^2
    norm_num
  rw [sumEq,limitEq] at cert
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    (le_of_mul_le_mul_left cert (pow_pos scale_pos _))

/-- The actual target lies strictly inside if the stated projected center and
weighted normal corrections satisfy their checked budgets. -/
theorem below_target (center : Phase) (x : Parameters) (z : Normal)
    (unit : ‖x‖ = 1) (hit : hits x)
    (gap : ‖targetRead (center - storedPhase)‖ ≤ (Cap2346Budget.centerBound : ℝ))
    (normal : ‖targetRead (normalCombination fun j => z j)‖ ≤ (Cap2346Budget.remainderBound : ℝ)) :
    ‖targetRead (chart center u h (r • x) z) + targetOffset Real.pi‖ < 1 := by
  let A := targetRead (chart storedPhase u h (r • x) 0) + targetOffset Real.pi
  let B := targetRead (center - storedPhase)
  let C := targetRead (normalCombination fun j => z j)
  have diff := target_difference targetRead storedPhase center u h (r • x) z
  have result : targetRead (chart center u h (r • x) z) + targetOffset Real.pi = A + C + B := by
    calc
      _ = A + (targetRead (chart center u h (r • x) z) -
          targetRead (chart storedPhase u h (r • x) 0)) := by dsimp [A]; abel
      _ = _ := by rw [diff]; dsimp [B,C]; abel
  rw [result]
  exact Cap2346Budget.interior (predictor_norm x unit hit) normal gap
    ((norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _))

#print axioms predictor_norm
#print axioms below_target
run_cmd do
  for decl in [``predictor_norm, ``below_target] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346Subdiv
