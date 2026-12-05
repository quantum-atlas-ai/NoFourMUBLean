import MUB6Joint.PilotBox.TangentDefect
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.TangentMatrixBounds
open Matrix

/-- Squared Frobenius norm of a real rectangular matrix. -/
def energy {m n : Type*} [Fintype m] [Fintype n] (a : Matrix m n ℝ) : ℝ :=
  ∑ i, ∑ j, (a i j)^2

/-- The squared entry bounds add to the squared Frobenius bound. -/
theorem energy_le {m n : Type*} [Fintype m] [Fintype n] (a : Matrix m n ℝ)
    (b : Matrix m n ℤ) (scale : ℤ) (positive : 0 < scale)
    (entry : ∀ i j, |a i j| ≤ (b i j : ℝ) / (scale : ℝ)) :
    energy a ≤ ((∑ i, ∑ j, (b i j)^2 : ℤ) : ℝ) / (scale : ℝ)^2 := by
  have hs : (0 : ℝ) < scale := by exact_mod_cast positive
  calc
    _ ≤ ∑ i, ∑ j, ((b i j : ℝ) / (scale : ℝ))^2 := Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => by
        have w := entry i j
        have h := pow_le_pow_left₀ (abs_nonneg _) w 2
        simpa only [sq_abs] using h
    _ = _ := by simp only [div_pow, Int.cast_sum, Int.cast_pow, Finset.sum_div]

/-- The matrix with the certified entry bounds acts with the certified Euclidean constant. -/
theorem action {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (a : Matrix m n ℝ) (c : ℝ) (hc : 0 ≤ c) (he : energy a ≤ c^2)
    (x : EuclideanSpace ℝ n) : ‖Matrix.toEuclideanLin a x‖ ≤ c * ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq]
  change (∑ i, (∑ j, a i j * x j)^2) ≤ c^2 * (∑ j, (x j)^2)
  calc
    _ ≤ ∑ i, (∑ j, (a i j)^2) * (∑ j, (x j)^2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (a i) (fun j => x j)
    _ = energy a * (∑ j, (x j)^2) := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right he (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The integer bound on the total defect follows from the sum of the certified row budgets. -/
theorem aggregate_rows (s : Tables) (b : TangentArithmetic.Inverse) (caps : Fin 21 → ℤ)
    (rows : ∀ i, TangentArithmetic.defectRow s b i * 2^40 ≤
      caps i * TangentArithmetic.defectScale^2)
    (total : (∑ i, caps i) * (2048 : ℤ)^2 ≤ 2^40) :
    (∑ i, TangentArithmetic.defectRow s b i) * (2048 : ℤ)^2 ≤
      TangentArithmetic.defectScale^2 := by
  have h : (∑ i, TangentArithmetic.defectRow s b i) * 2^40 ≤
      (∑ i, caps i) * TangentArithmetic.defectScale^2 := by
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => rows i
  apply (mul_le_mul_iff_right₀ (show (0 : ℤ) < 2^40 by norm_num)).mp
  calc
    _ = ((∑ i, TangentArithmetic.defectRow s b i) * 2^40) * (2048 : ℤ)^2 := by ring
    _ ≤ ((∑ i, caps i) * TangentArithmetic.defectScale^2) * (2048 : ℤ)^2 :=
      mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = ((∑ i, caps i) * (2048 : ℤ)^2) * TangentArithmetic.defectScale^2 := by ring
    _ ≤ 2^40 * TangentArithmetic.defectScale^2 := mul_le_mul_of_nonneg_right total (sq_nonneg _)
    _ = _ := mul_comm ..

/-- The integer defect check gives the required norm bound for I minus BA. -/
theorem defect_bound (s : Tables) (h : Matrix (Fin 6) (Fin 6) ℂ)
    (hs : ∀ i k, (box s (1/2^26) i k).Mem (h i k))
    (weights : TangentIntervals.BoundWeights s)
    (b : TangentArithmetic.Inverse)
    (checked : (∑ i, TangentArithmetic.defectRow s b i) * (2048 : ℤ)^2 ≤
      TangentArithmetic.defectScale^2) (x : EuclideanSpace ℝ (Fin 21)) :
    ‖x - Matrix.toEuclideanLin (TangentDefect.leftMatrix b)
      (Matrix.toEuclideanLin (TangentDefect.physicalNormal h) x)‖ ≤ ‖x‖ / 2048 := by
  let a : Matrix (Fin 21) (Fin 21) ℝ :=
    1 - TangentDefect.leftMatrix b * TangentDefect.physicalNormal h
  let den := TangentArithmetic.defectScale
  have hden : 0 < den := by
    norm_num [den, TangentArithmetic.defectScale, TangentArithmetic.productScale,
      TangentArithmetic.inverseScale, QatlibOpenQuestions.MUB6.SeedAtlas.NormalBasis.xscale,
      QatlibOpenQuestions.MUB6.SeedAtlas.NormalBasis.denominator]
  have dr : (0 : ℝ) < den := by exact_mod_cast hden
  have a_energy := energy_le a (Matrix.of (TangentArithmetic.defect s b)) den hden
    (TangentDefect.defect_entry s h hs weights b)
  have root : (∑ i, ∑ j, (TangentArithmetic.defect s b i j : ℝ)^2) * (2048 : ℝ)^2 ≤
      (den : ℝ)^2 := by
    exact_mod_cast checked
  have bounded : energy a ≤ (1 / 2048 : ℝ)^2 := by
    refine a_energy.trans ?_
    simp only [Int.cast_sum, Int.cast_pow, Matrix.of_apply]
    apply (div_le_iff₀ (sq_pos_of_pos dr)).mpr
    nlinarith only [root]
  have out := action a (1 / 2048) (by norm_num) bounded x
  have eqn : Matrix.toEuclideanLin a x = x - Matrix.toEuclideanLin (TangentDefect.leftMatrix b)
      (Matrix.toEuclideanLin (TangentDefect.physicalNormal h) x) := by
    apply PiLp.ext
    intro i
    change ((1 - TangentDefect.leftMatrix b * TangentDefect.physicalNormal h) *ᵥ
        (fun k => x k)) i = _
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    rfl
  rw [eqn] at out
  rw [div_eq_mul_inv, mul_comm ‖x‖]
  simpa only [one_div] using out

run_cmd do
  for nm in [``energy_le, ``action, ``aggregate_rows, ``defect_bound] do
    for ax in ← Lean.collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.TangentMatrixBounds
