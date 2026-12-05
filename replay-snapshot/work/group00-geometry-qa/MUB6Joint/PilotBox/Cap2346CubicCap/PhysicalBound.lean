import MUB6Joint.PilotBox.Cap2346CubicCap.Complete
import MUB6Joint.PilotBox.Cap2346CubicCap.WeightedEntries
import MUB6Joint.PilotBox.Cap2346AffineResidual.Direction
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.Cap2346CubicCap
open scoped BigOperators
open CapBoxRange CapBoxTree CapBoxCubic TensorColumns
open Cap2346Output (normal_output)
open Cap2346AffineResidual (normal numerator denominator normalized_direction)
open ProjectedCubic2346 (width widthScale scale)
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed2346 (caps)

private theorem scaled_cubic (s : ℝ) (c : Fin 4 → Fin 20 → ℝ)
    (x : Fin 4 → ℝ) (i : Fin 4) :
    eval (fun j k => s * c j k) (fun j => s * x j) i = s^4 * eval c x i := by
  simp only [eval, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The cubic enclosure applies to the actual weighted tensor on the unit
directions of the original cap of seed 2346 pointing to seed 2711. -/
theorem unit_bound (A : Matrix (Fin 21) (Fin 64) ℝ)
    (hA : ∀ i j, |A i j - (ProjectedCubic2346.midpoint i j : ℝ) / (scale : ℝ)| ≤
      (width i j : ℝ) / (widthScale : ℝ))
    (x : EuclideanSpace ℝ (Fin 4)) (unit : ∑ j, (x j)^2 = 1)
    (hit : (numerator : ℝ) ≤ (∑ j, (normal j : ℝ) * x j) * (denominator : ℝ)) :
    ‖(normal_output * A).toEuclideanLin (cube x)‖ ≤ 13806 := by
  let s : ℝ := 4294967296
  let y : Fin 4 → ℝ := fun j => s * x j
  let c (i : Fin 4) (k : Fin 20) : ℝ := ∑ j ∈ columns k, (normal_output * A) i j
  have s0 : 0 < s := by norm_num [s]
  have box : inside (![⟨-4294967296,4294967296⟩,⟨-4294967296,4294967296⟩,
                       ⟨-4294967296,4294967296⟩,⟨-4294967296,4294967296⟩] : Box) y := by
    intro j
    have sq : (x j)^2 ≤ 1 :=
      (Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)).trans_eq unit
    have vec : |x j| ≤ 1 :=
      (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by simpa only [sq_abs, one_pow] using sq)
    have lo := mul_le_mul_of_nonneg_left (abs_le.mp vec).1 s0.le
    have hi := mul_le_mul_of_nonneg_left (abs_le.mp vec).2 s0.le
    have bounds : -s ≤ y j ∧ y j ≤ s :=
      ⟨by simpa only [mul_neg, mul_one, y] using lo,
      by simpa only [mul_one, y] using hi⟩
    have endpoint : (![⟨-4294967296,4294967296⟩,⟨-4294967296,4294967296⟩,
        ⟨-4294967296,4294967296⟩,⟨-4294967296,4294967296⟩] : Box) j =
        (⟨-4294967296,4294967296⟩ : Range) := by
      fin_cases j <;> rfl
    rw [endpoint]
    simpa [Range.Mem, s] using bounds
  have unit_y : ∑ j, y j * y j = s*s := by
    calc
      _ = (s*s) * (∑ j, (x j)^2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by simp only [y]; ring
      _ = s*s := by rw [unit, mul_one]
  have side_y : (numerator : ℝ) * s ≤
      (∑ j, (normal j : ℝ) * y j) * (denominator : ℝ) := by
    have eq : (∑ j, (normal j : ℝ) * y j) = s * (∑ j, (normal j : ℝ) * x j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [y]; ring
    rw [eq, mul_assoc, mul_comm _ s]
    exact mul_le_mul_of_nonneg_left hit s0.le
  have accepted : check (tests 4294967296 normal numerator denominator
        (13806^2 * (4294967296 : ℤ)^8) coefficients) _ subdivision = true := checked
  have bound := checked_cap 4294967296 normal numerator denominator
    (13806^2 * (4294967296 : ℤ)^8) (by decide +kernel) coefficients
    (fun i k => s * c i k) (fun i k => weighted_entries A hA i k)
    _ subdivision accepted y box unit_y side_y
  change (∑ j, eval (fun i k => s * c i k) y j *
      eval (fun i k => s * c i k) y j) ≤ _ at bound
  simp_rw [show ∀ j, eval (fun i k => s * c i k) y j = s^4 * eval c x j
    from scaled_cubic s c x] at bound
  have powers : (∑ j, (s^4 * eval c x j) * (s^4 * eval c x j)) =
      s^8 * (∑ j, (eval c x j)^2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have limit : ((13806^2 * (4294967296 : ℤ)^8 : ℤ) : ℝ) = s^8 * (13806 : ℝ)^2 := by
    norm_num [s]
  rw [powers, limit] at bound
  have real_bound := le_of_mul_le_mul_left bound (pow_pos s0 8)
  have action (j : Fin 4) : (normal_output * A).toEuclideanLin (cube x) j = eval c x j :=
    grouped_action (normal_output * A) x j
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  simpa only [action] using real_bound

/-- At every positive radius, the original Cap001 test bounds the cubic
readout evaluated at the corresponding unit direction. -/
theorem on_cap (A : Matrix (Fin 21) (Fin 64) ℝ)
    (hA : ∀ i j, |A i j - (ProjectedCubic2346.midpoint i j : ℝ) / (scale : ℝ)| ≤
      (width i j : ℝ) / (widthScale : ℝ))
    {r : ℝ} (hr : 0 < r) (w : Fin 4 → ℝ)
    (sphere : ∑ j, (w j)^2 = r^2) (hit : (caps 1).Hits r w) :
    ‖(normal_output * A).toEuclideanLin
      (cube (WithLp.toLp 2 (fun j => w j / r)))‖ ≤ 13806 := by
  obtain ⟨unit, side⟩ := normalized_direction hr w sphere hit
  exact unit_bound A hA _ unit side

#print axioms on_cap
run_cmd do
  for ax in ← Lean.collectAxioms ``on_cap do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346CubicCap
