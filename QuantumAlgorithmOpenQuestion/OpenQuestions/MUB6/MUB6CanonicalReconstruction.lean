import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6ReducedCover
import QatlibDev.OpenQuestions.Mub6LocalT0.T0Neighborhood.CanonicalQuantitativeNeighborhood
import Qatlib.Concepts.UnbiasedBases.ThreeBasis.MutuallyUnbiased
open Qatlib.Concepts.UnbiasedBases.ThreeBasis
set_option backward.isDefEq.respectTransparency false
open QatlibDev.OpenQuestions.Mub6LocalT0.T0Neighborhood.CanonicalQuantitativeNeighborhood
open QatlibDev.OpenQuestions.Mub6Maximum.ThreeBasis

/-! Actual reconstruction bounds for the canonical exclusion cylinder. -/
namespace Qatlib.MUBReducedCover.Canonical
open MUB

open scoped Matrix

noncomputable def reconstructFirst (P : Matrix (Fin 4) (Fin 4) ℂ) : MatrixSix :=
  extendDephasedFirst (fillFirstRows (fillFirstColumns P))
noncomputable def reconstructOther (Y : Matrix (Fin 5) (Fin 5) ℂ) : MatrixSix :=
  extendDephasedOther (fillOtherRows Y)
noncomputable def targetP : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j => H i.castSucc.succ j.castSucc.succ
noncomputable def targetY : Matrix (Fin 5) (Fin 5) ℂ :=
  fun i j => K i.succ j.castSucc

private theorem sum_difference_bound {n : ℕ} (a b : Fin n → ℂ) (ε : ℝ)
    (h : ∀ i, ‖a i - b i‖ ≤ ε) :
    ‖(∑ i, a i) - ∑ i, b i‖ ≤ n * ε := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : Fin n, ‖a i - b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, ε := Finset.sum_le_sum (fun i _ => h i)
    _ = n * ε := by simp

private theorem fill_columns_bound (P Q : Matrix (Fin 4) (Fin 4) ℂ)
    (ε : ℝ) (hε : 0 ≤ ε) (h : ∀ i j, ‖P i j - Q i j‖ ≤ ε)
    (i : Fin 5) (j : Fin 4) :
    ‖fillFirstColumns P i j - fillFirstColumns Q i j‖ ≤ 4 * ε := by
  refine Fin.lastCases ?_ (fun a => ?_) i
  · change ‖(-1 - ∑ a, P a j) - (-1 - ∑ a, Q a j)‖ ≤ 4 * ε
    have he : (-1 - ∑ a, P a j) - (-1 - ∑ a, Q a j) =
        -((∑ a, P a j) - ∑ a, Q a j) := by ring
    rw [he, norm_neg]
    exact sum_difference_bound _ _ ε (fun a => h a j)
  · simpa [fillFirstColumns] using (h a j).trans (by linarith)

private theorem fill_rows_bound (P Q : Matrix (Fin 5) (Fin 4) ℂ)
    (ε : ℝ) (hε : 0 ≤ ε) (h : ∀ i j, ‖P i j - Q i j‖ ≤ ε)
    (i j : Fin 5) :
    ‖fillFirstRows P i j - fillFirstRows Q i j‖ ≤ 4 * ε := by
  refine Fin.lastCases ?_ (fun b => ?_) j
  · change ‖(-1 - ∑ b, P i b) - (-1 - ∑ b, Q i b)‖ ≤ 4 * ε
    have he : (-1 - ∑ b, P i b) - (-1 - ∑ b, Q i b) =
        -((∑ b, P i b) - ∑ b, Q i b) := by ring
    rw [he, norm_neg]
    exact sum_difference_bound _ _ ε (h i)
  · simpa [fillFirstRows] using (h i b).trans (by linarith)

/-- All affine entries, including the twice-reconstructed corner, are controlled. -/
theorem reconstructFirst_bound (P Q : Matrix (Fin 4) (Fin 4) ℂ)
    (ε : ℝ) (hε : 0 ≤ ε) (h : ∀ i j, ‖P i j - Q i j‖ ≤ ε)
    (i j : Fin 6) :
    ‖reconstructFirst P i j - reconstructFirst Q i j‖ ≤ 16 * ε := by
  refine Fin.cases ?_ (fun a => ?_) i
  · simpa [reconstructFirst, extendDephasedFirst] using (show (0 : ℝ) ≤ 16 * ε by positivity)
  · refine Fin.cases ?_ (fun b => ?_) j
    · simpa [reconstructFirst, extendDephasedFirst] using (show (0 : ℝ) ≤ 16 * ε by positivity)
    · have h' := fill_rows_bound (fillFirstColumns P) (fillFirstColumns Q)
        (4 * ε) (by positivity) (fill_columns_bound P Q ε hε h) a b
      change ‖fillFirstRows (fillFirstColumns P) a b -
        fillFirstRows (fillFirstColumns Q) a b‖ ≤ 16 * ε
      linarith [h']

/-- The other matrices have only one affine completion, costing five times the error. -/
theorem reconstructOther_bound (Y V : Matrix (Fin 5) (Fin 5) ℂ)
    (ε : ℝ) (hε : 0 ≤ ε) (h : ∀ i j, ‖Y i j - V i j‖ ≤ ε)
    (i j : Fin 6) :
    ‖reconstructOther Y i j - reconstructOther V i j‖ ≤ 5 * ε := by
  refine Fin.cases ?_ (fun a => ?_) i
  · simpa [reconstructOther, extendDephasedOther] using (show (0 : ℝ) ≤ 5 * ε by positivity)
  · refine Fin.lastCases ?_ (fun b => ?_) j
    · change ‖(-(∑ b, Y a b)) - (-(∑ b, V a b))‖ ≤ 5 * ε
      have he : (-(∑ b, Y a b)) - (-(∑ b, V a b)) =
          -((∑ b, Y a b) - ∑ b, V a b) := by ring
      rw [he, norm_neg]
      exact sum_difference_bound _ _ ε (h a)
    · simpa [reconstructOther, extendDephasedOther, fillOtherRows]
        using (h a b).trans (by linarith)

private theorem H_row (j : Fin 6) : H 0 j = 1 := by fin_cases j <;> rfl
private theorem H_col (i : Fin 6) : H i 0 = 1 := by fin_cases i <;> rfl
private theorem K_row (j : Fin 6) : K 0 j = 1 := by fin_cases j <;> rfl

/-- The certified canonical matrix is reconstructed exactly, not approximately. -/
theorem reconstruct_targetP : reconstructFirst targetP = H := by
  let X : Matrix (Fin 5) (Fin 4) ℂ := fun i j => H i.succ j.castSucc.succ
  let V : Matrix (Fin 5) (Fin 5) ℂ := fun i j => H i.succ j.succ
  have hcols : fillFirstColumns targetP = X := by
    apply fillFirstColumns_restrict X
    intro j
    exact dephased_first_internal_column_sum H H_gram H_row H_col j.castSucc
  have hrows : fillFirstRows X = V := by
    apply fillFirstRows_restrict V
    intro i
    exact dephased_first_internal_row_sum H H_gram H_row H_col i
  rw [reconstructFirst, hcols, hrows]
  exact extendDephasedFirst_restrict H H_row H_col

theorem reconstruct_targetY : reconstructOther targetY = K := by
  have hrows : fillOtherRows targetY = fun i j => K i.succ j := by
    apply fillOtherRows_restrict (fun i j => K i.succ j)
    intro i
    exact hadamard_row_sum_zero K K_gram K_row i.succ (by simp)
  rw [reconstructOther, hrows]
  exact extendDephasedOther_restrict K K_row

/-- Tolerance on retained complex entries, before affine reconstruction. -/
def retainedTolerance : ℚ := 3 / 1000000000000000

/-- The third Hadamard remains arbitrary: only the first two retained blocks are close. -/
theorem no_feasible_near_targets (t : Reduced)
    (hP : ∀ i j, ‖t.P i j - targetP i j‖ ≤ (retainedTolerance : ℝ))
    (hY : ∀ i j, ‖t.Y i j - targetY i j‖ ≤ (retainedTolerance : ℝ)) :
    ¬ Feasible t := by
  intro ht
  have hfull : IsHadamardTriple (reconstructFirst t.P)
      (reconstructOther t.Y) (reconstructOther t.Z) := ht
  rcases hfull with ⟨_, _, _, _, _, hZ, _, hPZ, hYZ⟩
  apply no_flat_extension_within_radius (reconstructFirst t.P)
    (reconstructOther t.Y) (fun i => reconstructOther t.Z i 0) rfl (fun i => hZ i 0)
  · intro i j
    have h := reconstructFirst_bound t.P targetP (retainedTolerance : ℝ)
      (by norm_num [retainedTolerance]) hP i j
    rw [reconstruct_targetP] at h
    exact h.trans (by norm_num [retainedTolerance, certifiedRadius])
  · intro i j
    have h := reconstructOther_bound t.Y targetY (retainedTolerance : ℝ)
      (by norm_num [retainedTolerance]) hY i j
    rw [reconstruct_targetY] at h
    exact h.trans (by norm_num [retainedTolerance, certifiedRadius])
  · intro j; rw [inner_matrixColumns]; exact hPZ j 0
  · intro j; rw [inner_matrixColumns]; exact hYZ j 0
end Qatlib.MUBReducedCover.Canonical
