module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstTangent
import Lean.Util.CollectAxioms

/-!
# A rational Jacobian box implies a real entrywise error bound
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace QatlibOpenQuestions.MUB6.SeedAtlas.GenericJacobianBox

open NormalGram (lift N K)
open NormalBasis (frame frame_int xnum xscale)
open ExactCenterGram (H6 weighted normalJac)
open StoredJacobian (rows rowIndex)
open FirstTangent (jac_frame jac_mul)

/-- The exact rational difference of the two frozen-frame entries used by a source row. -/
def d (i : K) (k : Fin 6) (j : N) : ℚ :=
  ((xnum ((rows (rowIndex i)).1, k) j - xnum ((rows (rowIndex i)).2, k) j : ℤ) : ℚ) /
    (xscale : ℚ)

private theorem difference_representation (i : K) (k : Fin 6) (j : N) :
    frame ((rows (rowIndex i)).1, k) j - frame ((rows (rowIndex i)).2, k) j =
      (d i k j : ℝ) := by
  rw [frame_int, frame_int]
  simp [d, sub_div]

/-- A finite rational box for the midpoints and radii bounds every real physical entry. -/
theorem physical_entry_error (m : H6) (ref : Matrix K N ℚ)
    (a b : K → Fin 6 → ℚ) (δ : ℚ)
    (weight : ∀ i k, |weighted m i k - (a i k : ℝ)| ≤ (b i k : ℝ))
    (box : ∀ i j, |ref i j - ∑ k, a i k * d i k j| +
      ∑ k, b i k * |d i k j| ≤ δ) :
    ∀ i j, |lift ref i j - normalJac m i j| ≤ (δ : ℝ) := by
  intro i j
  have hbox := (Rat.cast_le (K := ℝ)).mpr (box i j)
  push_cast at hbox
  have hJac : normalJac m i j = ∑ k, weighted m i k * (d i k j : ℝ) := by
    rw [← jac_frame, jac_mul]
    simp only [difference_representation]
  change |(ref i j : ℝ) - normalJac m i j| ≤ (δ : ℝ)
  rw [hJac]
  calc
    |(ref i j : ℝ) - ∑ k, weighted m i k * (d i k j : ℝ)| ≤
        |(ref i j : ℝ) - ∑ k, (a i k : ℝ) * (d i k j : ℝ)| +
          |(∑ k, (a i k : ℝ) * (d i k j : ℝ)) -
            ∑ k, weighted m i k * (d i k j : ℝ)| :=
      abs_sub_le _ _ _
    _ ≤ |(ref i j : ℝ) - ∑ k, (a i k : ℝ) * (d i k j : ℝ)| +
          ∑ k, |((a i k : ℝ) - weighted m i k) * (d i k j : ℝ)| := by
      apply add_le_add_right
      rw [← Finset.sum_sub_distrib]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro k _
      rw [sub_mul]
    _ ≤ |(ref i j : ℝ) - ∑ k, (a i k : ℝ) * (d i k j : ℝ)| +
          ∑ k, (b i k : ℝ) * |(d i k j : ℝ)| := by
      apply add_le_add_right
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      rw [abs_sub_comm]
      exact weight i k
    _ ≤ (δ : ℝ) := hbox

#print axioms physical_entry_error
open Lean in
run_cmd do
  for a in ← collectAxioms ``physical_entry_error do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
      throwError "physical_entry_error imports {a}"

end QatlibOpenQuestions.MUB6.SeedAtlas.GenericJacobianBox
