import MUB6Joint.PilotBox.TangentCoordinates
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.TangentDefect
open Matrix
open QatlibOpenQuestions.MUB6.SeedAtlas.NormalBasis (expanded xscale denominator)
open TangentArithmetic TangentIntervals

/-- The dyadic linear map proposed as a left approximate inverse. -/
noncomputable def leftMatrix (b : Inverse) : Matrix (Fin 21) (Fin 30) ℝ :=
  Matrix.of fun i p => (b i p : ℝ) / (inverseScale : ℝ)

/-- The physical Gram derivative on the original frozen normal columns. -/
noncomputable def physicalNormal (h : Matrix (Fin 6) (Fin 6) ℂ) : Matrix (Fin 30) (Fin 21) ℝ :=
  Matrix.of (derivative h expanded xscale)

theorem residual_entry (s : Tables) (h : Matrix (Fin 6) (Fin 6) ℂ)
    (hs : ∀ i k, (box s (1/2^26) i k).Mem (h i k)) (weights : BoundWeights s)
    {n : ℕ} (x : Grid n) (den : ℤ) (positive : 0 < den) (p : Fin 30) (j : Fin n) :
    |derivative h x den p j| ≤
      (((absInt (mid s x p j) + radius s x p j : ℤ) : ℝ)) / ((productScale : ℝ) * den) := by
  have hd : (0 : ℝ) < (productScale : ℝ) * (den : ℝ) := by
    apply mul_pos (by norm_num [productScale])
    exact_mod_cast positive
  have b := target_error (target := 0) (derivative_error s h hs weights x den positive p j)
  rw [zero_sub, zero_sub, abs_neg, abs_neg, abs_div, abs_of_pos hd, ← add_div] at b
  simpa only [Int.cast_add, cast_absInt] using b

/-- The bound used for each matrix entry of the defect is uniform on the physical center box. -/
theorem defect_entry (s : Tables) (h : Matrix (Fin 6) (Fin 6) ℂ)
    (hs : ∀ i k, (box s (1/2^26) i k).Mem (h i k)) (weights : BoundWeights s)
    (b : Inverse) (i j : Fin 21) :
    |((1 - leftMatrix b * physicalNormal h) : Matrix (Fin 21) (Fin 21) ℝ) i j| ≤
      (defect s b i j : ℝ) / (defectScale : ℝ) := by
  let d : ℝ := (productScale : ℝ) * (xscale : ℝ)
  let a := fun p : Fin 30 => (b i p : ℝ) / (inverseScale : ℝ)
  let f := fun p => derivative h expanded xscale p j
  let m := fun p => (mid s expanded p j : ℝ) / d
  let r := fun p => (radius s expanded p j : ℝ) / d
  let M := ∑ p : Fin 30, b i p * mid s expanded p j
  let R := ∑ p : Fin 30, absInt (b i p) * radius s expanded p j
  have dx : 0 < xscale := by norm_num [xscale, denominator]
  have di : (0 : ℝ) < inverseScale := by norm_num [inverseScale]
  have hd : (0 : ℝ) < defectScale := by norm_num [defectScale, productScale, xscale, denominator, inverseScale]
  have hm : (∑ p, a p * m p) = (M : ℝ) / (defectScale : ℝ) := by
    simp only [M, Int.cast_sum, Int.cast_mul, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro p _
    simp only [a, m, d, defectScale, Int.cast_mul]
    ring
  have hr : (∑ p, |a p| * r p) = (R : ℝ) / (defectScale : ℝ) := by
    simp only [R, Int.cast_sum, Int.cast_mul, Finset.sum_div, cast_absInt]
    apply Finset.sum_congr rfl
    intro p _
    simp only [a, r, d, defectScale, Int.cast_mul, abs_div, abs_of_pos di]
    ring
  have hlin := linear_error a f m r
    (fun p => derivative_error s h hs weights expanded xscale dx p j)
  rw [hm, hr] at hlin
  let id : ℤ := if i = j then defectScale else 0
  have identity : (1 : Matrix (Fin 21) (Fin 21) ℝ) i j = (id : ℝ) / (defectScale : ℝ) := by
    by_cases same : i = j
    · simp [Matrix.one_apply, id, same, hd.ne']
    · simp [id, same]
  have value := target_error (target := (id : ℝ) / (defectScale : ℝ)) hlin
  rw [← sub_div, abs_div, abs_of_pos hd, ← add_div] at value
  simpa only [Matrix.sub_apply, Matrix.mul_apply, leftMatrix, physicalNormal, Matrix.of_apply,
    identity, a, f, defect, M, R, id, Int.cast_add, Int.cast_sub, cast_absInt] using value

run_cmd do
  for nm in [``residual_entry, ``defect_entry] do
    for ax in ← Lean.collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.TangentDefect
