import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.CompletionBlockData
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace QuantumAlgorithm.OpenQuestions.MUB6

open scoped Matrix BigOperators

private theorem completion_column_gram_split
    (H : Matrix (Fin 6) (Fin 6) ℂ) (i j : Fin 6) :
    (Hᴴ * H) i j =
      (∑ k : Fin 2, star (H (Fin.castAdd 4 k) i) * H (Fin.castAdd 4 k) j) +
      ∑ k : Fin 4, star (H (Fin.natAdd 2 k) i) * H (Fin.natAdd 2 k) j := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Fin.sum_univ_add (a := 2) (b := 4) (fun k => star (H k i) * H k j)

private theorem completion_row_gram_split
    (H : Matrix (Fin 6) (Fin 6) ℂ) (i j : Fin 6) :
    (H * Hᴴ) i j =
      (∑ k : Fin 2, H i (Fin.castAdd 4 k) * star (H j (Fin.castAdd 4 k))) +
      ∑ k : Fin 4, H i (Fin.natAdd 2 k) * star (H j (Fin.natAdd 2 k)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Fin.sum_univ_add (a := 2) (b := 4) (fun k => H i k * star (H j k))

private theorem completion_bottom_ne_top (i : Fin 4) (j : Fin 2) :
    (Fin.natAdd 2 i : Fin 6) ≠ Fin.castAdd 4 j := by
  intro he
  have hv := congrArg Fin.val he
  simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
  omega

/-- The two Gram identities of the actual six-dimensional matrix imply all
four block Gram identities and both cross-block orthogonality relations. -/
theorem completion_actual_block_grams (H : Matrix (Fin 6) (Fin 6) ℂ)
    (hColumn : Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hRow : H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)) :
    let E := completionBlockE H
    let B := completionBlockB H
    let C := completionBlockC H
    let D := completionBlockD H
    Eᴴ * E + Cᴴ * C = (6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    Bᴴ * B + Dᴴ * D = (6 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
    E * Eᴴ + B * Bᴴ = (6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    C * Cᴴ + D * Dᴴ = (6 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
    D * Bᴴ = -(C * Eᴴ) ∧ Cᴴ * D = -(Eᴴ * B) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    have he := congrArg
      (fun M : Matrix (Fin 6) (Fin 6) ℂ => M (Fin.castAdd 4 i) (Fin.castAdd 4 j)) hColumn
    dsimp only at he
    rw [completion_column_gram_split] at he
    simpa only [completionBlockE, completionBlockC, Matrix.submatrix_apply,
      Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.one_apply, Fin.castAdd_inj] using he
  · ext i j
    have he := congrArg
      (fun M : Matrix (Fin 6) (Fin 6) ℂ => M (Fin.natAdd 2 i) (Fin.natAdd 2 j)) hColumn
    dsimp only at he
    rw [completion_column_gram_split] at he
    simpa only [completionBlockB, completionBlockD, Matrix.submatrix_apply,
      Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.one_apply, Fin.natAdd_inj] using he
  · ext i j
    have he := congrArg
      (fun M : Matrix (Fin 6) (Fin 6) ℂ => M (Fin.castAdd 4 i) (Fin.castAdd 4 j)) hRow
    dsimp only at he
    rw [completion_row_gram_split] at he
    simpa only [completionBlockE, completionBlockB, Matrix.submatrix_apply,
      Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.one_apply, Fin.castAdd_inj] using he
  · ext i j
    have he := congrArg
      (fun M : Matrix (Fin 6) (Fin 6) ℂ => M (Fin.natAdd 2 i) (Fin.natAdd 2 j)) hRow
    dsimp only at he
    rw [completion_row_gram_split] at he
    simpa only [completionBlockC, completionBlockD, Matrix.submatrix_apply,
      Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.one_apply, Fin.natAdd_inj] using he
  · have hCross : completionBlockC H * (completionBlockE H)ᴴ +
        completionBlockD H * (completionBlockB H)ᴴ = 0 := by
      ext i j
      have he := congrArg
        (fun M : Matrix (Fin 6) (Fin 6) ℂ => M (Fin.natAdd 2 i) (Fin.castAdd 4 j)) hRow
      dsimp only at he
      rw [completion_row_gram_split] at he
      simpa [completionBlockC, completionBlockE, completionBlockD, completionBlockB,
        Matrix.mul_apply, completion_bottom_ne_top i j] using he
    apply eq_neg_iff_add_eq_zero.mpr
    simpa only [add_comm] using hCross
  · have hCross : (completionBlockE H)ᴴ * completionBlockB H +
        (completionBlockC H)ᴴ * completionBlockD H = 0 := by
      ext i j
      have he := congrArg
        (fun M : Matrix (Fin 6) (Fin 6) ℂ => M (Fin.castAdd 4 i) (Fin.natAdd 2 j)) hColumn
      dsimp only at he
      rw [completion_column_gram_split] at he
      simpa [completionBlockE, completionBlockB, completionBlockC, completionBlockD,
        Matrix.mul_apply, (completion_bottom_ne_top j i).symm] using he
    apply eq_neg_iff_add_eq_zero.mpr
    simpa only [add_comm] using hCross

end QuantumAlgorithm.OpenQuestions.MUB6
