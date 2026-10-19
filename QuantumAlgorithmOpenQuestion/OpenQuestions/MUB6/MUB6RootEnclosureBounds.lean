import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6RootMeanValue
import Mathlib.Tactic.GCongr

namespace QuantumAlgorithm.MUB6Root
open scoped BigOperators Matrix

def errorMatrix {n : ℕ} (M C D : Mat n) : Mat n :=
  fun i j => |(1-M*C) i j| + ∑ k, |M i k| * D k j

theorem errorMatrix_nonneg {n : ℕ} (M C D : Mat n)
    (hD : ∀ i j, 0 ≤ D i j) (i j : Fin n) : 0 ≤ errorMatrix M C D i j :=
  add_nonneg (abs_nonneg _) (Finset.sum_nonneg (fun k _ => mul_nonneg (abs_nonneg _) (hD k j)))

theorem errorMatrix_bound {n : ℕ} (M A C D : Mat n)
    (hA : ∀ i j, |A i j-C i j| ≤ D i j) (i j : Fin n) :
    |(1-M*A) i j| ≤ errorMatrix M C D i j := by
  have hid : 1-M*A = (1-M*C) - M*(A-C) := by rw [Matrix.mul_sub]; abel
  rw [hid]
  calc
    _ ≤ |(1-M*C) i j| + |(M*(A-C)) i j| := abs_sub _ _
    _ ≤ |(1-M*C) i j| + ∑ k, |M i k| * D k j := by
      gcongr
      change |∑ k, M i k * (A k j-C k j)| ≤ _
      calc
        _ ≤ ∑ k, |M i k * (A k j-C k j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ _ := Finset.sum_le_sum (fun k _ => by rw [abs_mul]; gcongr; exact hA k j)

theorem mulVec_abs_bound {n : ℕ} (A E : Mat n) (x r : Vec n)
    (hA : ∀ i j, |A i j| ≤ E i j) (hE : ∀ i j, 0 ≤ E i j)
    (hx : ∀ j, |x j| ≤ r j) (i : Fin n) : |(A *ᵥ x) i| ≤ ∑ j, E i j * r j := by
  calc
    _ ≤ ∑ j, |A i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum (fun j _ => by
      rw [abs_mul]
      exact mul_le_mul (hA i j) (hx j) (abs_nonneg _) (hE i j))

/-- A certified enclosure of every zero, allowing even a singular preconditioner. -/
theorem zero_image_bound {n : ℕ} (F : Vec n → Vec n) (m x f fr r : Vec n)
    (M A C D : Mat n) (hz : F x=0) (hsec : F x-F m=A *ᵥ (x-m))
    (hf : ∀ j, |F m j-f j| ≤ fr j) (hx : ∀ j, |x j-m j| ≤ r j)
    (hA : ∀ i j, |A i j-C i j| ≤ D i j) (hD : ∀ i j, 0 ≤ D i j) (i : Fin n) :
    |x i-(m-M *ᵥ f) i| ≤
      (∑ k, |M i k| * fr k) + ∑ j, errorMatrix M C D i j * r j := by
  have hi := congrFun (zero_identity F m x M A hz hsec) i
  have hid : x i-(m-M *ᵥ f) i =
      -(M *ᵥ (F m-f)) i + ((1-M*A) *ᵥ (x-m)) i := by
    rw [Matrix.mulVec_sub]
    simp only [Pi.sub_apply,Pi.add_apply] at hi ⊢
    linarith
  rw [hid]
  calc
    _ ≤ |(M *ᵥ (F m-f)) i| + |((1-M*A) *ᵥ (x-m)) i| := by simpa using abs_add_le (-(M *ᵥ (F m-f)) i) _
    _ ≤ _ := add_le_add
      (mulVec_abs_bound M (fun k j => |M k j|) (F m-f) fr (fun _ _ => le_rfl) (fun _ _ => abs_nonneg _) hf i)
      (mulVec_abs_bound (1-M*A) (errorMatrix M C D) (x-m) r (errorMatrix_bound M A C D hA) (errorMatrix_nonneg M C D hD) hx i)

end QuantumAlgorithm.MUB6Root
