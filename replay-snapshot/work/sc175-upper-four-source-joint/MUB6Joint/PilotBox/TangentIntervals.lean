import MUB6Joint.PilotBox.TangentArithmetic
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasExactCenterGram
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.TangentIntervals
open QatlibOpenQuestions.MUB6.SeedAtlas.Orientation
open QatlibOpenQuestions.MUB6.SeedAtlas.StoredJacobian (rows rowIndex isImag)

open QatlibOpenQuestions.MUB6.SeedAtlas.ExactCenterGram (coBox component_mem weighted)
open TangentArithmetic

/-- The interval for one physical Gram derivative coefficient in the published row order. -/
def weightBox (s : Tables) (p : Fin 30) (k : Fin 6) : RBall :=
  coBox (isImag p) (box s (1/2^26) (rows (rowIndex p)).1 k *
    (box s (1/2^26) (rows (rowIndex p)).2 k).conj)

/-- The arithmetic checks use the midpoint and radius of the actual complex product box. -/
def BoundWeights (s : Tables) : Prop := ∀ p k,
  (weightBox s p k).m = (coefficient s p k : ℚ) / (productScale : ℚ) ∧
    (weightBox s p k).r = (width s p k : ℚ) / (productScale : ℚ)

/-- The complex multiplication and conjugation checks enclose every real Jacobian weight. -/
theorem weight_mem (s : Tables) (h : Matrix (Fin 6) (Fin 6) ℂ)
    (hs : ∀ i k, (box s (1/2^26) i k).Mem (h i k)) (p : Fin 30) (k : Fin 6) :
    (weightBox s p k).Mem (weighted h p k) :=
  component_mem _ (CBox.mul_mem (hs _ k) (CBox.conj_mem (hs _ k)))

theorem weight_error (s : Tables) (h : Matrix (Fin 6) (Fin 6) ℂ)
    (hs : ∀ i k, (box s (1/2^26) i k).Mem (h i k)) (weights : BoundWeights s)
    (p : Fin 30) (k : Fin 6) :
    |weighted h p k - (coefficient s p k : ℝ) / (productScale : ℝ)| ≤
      (width s p k : ℝ) / (productScale : ℝ) := by
  have mem := weight_mem s h hs p k
  unfold RBall.Mem at mem
  rw [(weights p k).1, (weights p k).2] at mem
  simpa only [Rat.cast_div, Rat.cast_intCast] using mem

/-- A linear combination of the weights has the sum of the scaled coordinate errors. -/
theorem linear_error {ι : Type*} [Fintype ι] (w actual mid rad : ι → ℝ)
    (h : ∀ i, |actual i - mid i| ≤ rad i) :
    |(∑ i, w i * actual i) - (∑ i, w i * mid i)| ≤ ∑ i, |w i| * rad i := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |w i * actual i - w i * mid i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

/-- An interval error around the dyadic midpoint also bounds distance to a chosen target. -/
theorem target_error {x mid target radius : ℝ} (h : |x - mid| ≤ radius) :
    |target - x| ≤ |target - mid| + radius := by
  calc
    |target - x| ≤ |target - mid| + |mid - x| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add le_rfl ((abs_sub_comm mid x).trans_le h)

/-- The integer absolute value casts to the usual real absolute value. -/
theorem cast_absInt (x : ℤ) : (absInt x : ℝ) = |(x : ℝ)| := by
  unfold absInt
  rw [Int.natCast_natAbs, Int.cast_abs]

/-- Apply the genuine physical Gram derivative to a fixed scaled integer frame. -/
noncomputable def derivative {n : ℕ} (h : Matrix (Fin 6) (Fin 6) ℂ) (x : Grid n)
    (den : ℤ) (p : Fin 30) (j : Fin n) : ℝ :=
  ∑ k : Fin 6, ((rowDifference x p k j : ℤ) : ℝ) / (den : ℝ) * weighted h p k

theorem derivative_error {n : ℕ} (s : Tables) (h : Matrix (Fin 6) (Fin 6) ℂ)
    (hs : ∀ i k, (box s (1/2^26) i k).Mem (h i k)) (weights : BoundWeights s)
    (x : Grid n) (den : ℤ) (positive : 0 < den) (p : Fin 30) (j : Fin n) :
    |derivative h x den p j - (mid s x p j : ℝ) / ((productScale : ℝ) * den)| ≤
      (radius s x p j : ℝ) / ((productScale : ℝ) * den) := by
  let a := fun k => (rowDifference x p k j : ℝ) / (den : ℝ)
  let m := fun k => (coefficient s p k : ℝ) / (productScale : ℝ)
  let r := fun k => (width s p k : ℝ) / (productScale : ℝ)
  have msum : (∑ k, a k * m k) = (mid s x p j : ℝ) / ((productScale : ℝ) * den) := by
    simp only [mid, Int.cast_sum, Int.cast_mul, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [a, m]
    ring
  have rsum : (∑ k, |a k| * r k) = (radius s x p j : ℝ) / ((productScale : ℝ) * den) := by
    have den_nonnegative : (0 : ℝ) ≤ den := by exact_mod_cast positive.le
    simp only [radius, Int.cast_sum, Int.cast_mul, Finset.sum_div, a, r, abs_div,
      abs_of_nonneg den_nonnegative, cast_absInt]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hlin := linear_error a (weighted h p) m r (weight_error s h hs weights p)
  rw [msum, rsum] at hlin
  exact hlin

run_cmd do
  for nm in [``weight_mem, ``weight_error, ``linear_error, ``target_error, ``cast_absInt, ``derivative_error] do
    for ax in ← Lean.collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.TangentIntervals
