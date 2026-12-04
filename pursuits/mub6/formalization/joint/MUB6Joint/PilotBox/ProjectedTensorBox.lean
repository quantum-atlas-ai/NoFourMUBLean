import MUB6Joint.PilotBox.TangentDefect

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.ProjectedTensorBox
open Matrix TangentArithmetic TangentIntervals
open QatlibOpenQuestions.MUB6.SeedAtlas.ExactCenterGram (weighted)

/-- Signed products of row differences in the ordered tensor basis. -/
abbrev Products (n : ℕ) := Fin 30 → Fin 6 → Fin n → ℤ

/-- Integer numerator of the projected tensor midpoint. -/
def midpoint {n : ℕ} (s : Tables) (b : Inverse) (m : Products n)
    (sample : Fin 30 → Fin 30) (i : Fin 21) (j : Fin n) : ℤ :=
  ∑ p, ∑ k, b i p * m p k j * coefficient s (sample p) k

/-- Integer numerator of an outward entry radius for the projected tensor. -/
def width {n : ℕ} (s : Tables) (b : Inverse) (m : Products n)
    (sample : Fin 30 → Fin 30) (i : Fin 21) (j : Fin n) : ℤ :=
  ∑ p, ∑ k, absInt (b i p * m p k j) * TangentArithmetic.width s (sample p) k

/-- Tensor entries formed with genuine central Hadamard products and the fixed left projection. -/
noncomputable def physical {n : ℕ} (h : Matrix (Fin 6) (Fin 6) ℂ) (b : Inverse) (m : Products n)
    (sample : Fin 30 → Fin 30) (den : ℤ) : Matrix (Fin 21) (Fin n) ℝ :=
  Matrix.of fun i j => ∑ p, ∑ k,
    ((b i p * m p k j : ℤ) : ℝ) / ((inverseScale : ℝ) * den) * weighted h (sample p) k

/-- Common denominator of the integer midpoints and widths. -/
def scale (den : ℤ) : ℤ := inverseScale * den * productScale

/-- Exact complex product boxes enclose the full projected tensor, with no floating-point bound. -/
theorem entry_mem {n : ℕ} (s : Tables) (h : Matrix (Fin 6) (Fin 6) ℂ)
    (hs : ∀ i k, (box s (1/2^26) i k).Mem (h i k)) (weights : BoundWeights s)
    (b : Inverse) (m : Products n) (sample : Fin 30 → Fin 30) (den : ℤ) (positive : 0 < den)
    (i : Fin 21) (j : Fin n) :
    |physical h b m sample den i j - (midpoint s b m sample i j : ℝ) / (scale den : ℝ)| ≤
      (width s b m sample i j : ℝ) / (scale den : ℝ) := by
  let c : ℝ := (inverseScale : ℝ) * (den : ℝ)
  let a := fun x : Fin 30 × Fin 6 => ((b i x.1 * m x.1 x.2 j : ℤ) : ℝ) / c
  let mid := fun x : Fin 30 × Fin 6 => (coefficient s (sample x.1) x.2 : ℝ) / (productScale : ℝ)
  let rad := fun x : Fin 30 × Fin 6 =>
    (TangentArithmetic.width s (sample x.1) x.2 : ℝ) / (productScale : ℝ)
  have dp : (0 : ℝ) ≤ den := by exact_mod_cast positive.le
  have cp : 0 ≤ c := mul_nonneg (by norm_num [inverseScale]) dp
  have center_eq : (∑ x, a x * mid x) = (midpoint s b m sample i j : ℝ) / (scale den : ℝ) := by
    simp only [midpoint, scale, c, a, mid, Fintype.sum_prod_type, Int.cast_sum, Int.cast_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have width_eq : (∑ x, |a x| * rad x) = (width s b m sample i j : ℝ) / (scale den : ℝ) := by
    simp only [width, scale, a, rad, Fintype.sum_prod_type, Int.cast_sum, Int.cast_mul, Finset.sum_div,
      abs_div, abs_of_nonneg cp, cast_absInt, abs_mul, c]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have enclosure := linear_error a (fun x => weighted h (sample x.1) x.2) mid rad
    (fun x => weight_error s h hs weights (sample x.1) x.2)
  rw [center_eq, width_eq] at enclosure
  simpa only [Fintype.sum_prod_type, a, c, physical, Matrix.of_apply] using enclosure

#print axioms entry_mem
run_cmd do
  for ax in ← Lean.collectAxioms ``entry_mem do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.ProjectedTensorBox
