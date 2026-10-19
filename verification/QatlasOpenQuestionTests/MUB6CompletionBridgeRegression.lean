import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.UnitaryBasisBridge
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.ProjectedCompletionIdentity
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

open scoped Matrix BigOperators
open QuantumAlgorithm.OpenQuestions.MUB6

namespace QuantumAlgorithm.Tests.MUB6CompletionBridgeRegression

/-- The complete frozen reverse coordinate type, including dimension zero. -/
example : ∀ {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ),
    basisCoordinateMatrix (EuclideanSpace.basisFun (Fin d) ℂ)
      (basisFromUnitary U hU) = U := @basis_from_unitary_coordinates

/-- Exact original inner products, rather than only their squared moduli. -/
example : ∀ {d : ℕ} (U V : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ) (i j : Fin d),
    inner ℂ (basisFromUnitary U hU i) (basisFromUnitary V hV j) =
      (Uᴴ * V) i j := @basis_from_unitary_inner

/-- The conditional three-family output retains actual complete bases. -/
example : ∀ (U : Fin 3 → Matrix (Fin 6) (Fin 6) ℂ)
    (hU : ∀ r, U r ∈ Matrix.unitaryGroup (Fin 6) ℂ),
    (∀ r s, r ≠ s → ∀ i j,
      Complex.normSq (((U r)ᴴ * U s) i j) = (1 / 6 : ℝ)) →
    let b : Fin 3 → Basis6 := fun r => basisFromUnitary (U r) (hU r)
    BasisMUBFamily b ∧
      (∀ r, basisCoordinateMatrix (EuclideanSpace.basisFun (Fin 6) ℂ) (b r) = U r) :=
  @unitary_three_mub_basis_realization

/-- This consumer gives the original existence conclusion once actual matrix
inputs have been proved. It does not assert an unconditional three-basis witness. -/
example (U : Fin 3 → Matrix (Fin 6) (Fin 6) ℂ)
    (hU : ∀ r, U r ∈ Matrix.unitaryGroup (Fin 6) ℂ)
    (hMUB : ∀ r s, r ≠ s → ∀ i j,
      Complex.normSq (((U r)ᴴ * U s) i j) = (1 / 6 : ℝ)) :
    ∃ b : Fin 3 → Basis6, BasisMUBFamily b :=
  ⟨fun r => basisFromUnitary (U r) (hU r),
    (unitary_three_mub_basis_realization U hU hMUB).1⟩

private def phasePermutation : Matrix (Fin 6) (Fin 6) ℂ :=
  Complex.I • (Equiv.swap (0 : Fin 6) 1).permMatrix ℂ

private theorem phasePermutation_unitary :
    phasePermutation ∈ Matrix.unitaryGroup (Fin 6) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  simp only [phasePermutation, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_permMatrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [← Matrix.permMatrix_mul]
  simp

/-- The inverse construction preserves a nonreal off-diagonal column exactly. -/
example :
    basisCoordinateMatrix (EuclideanSpace.basisFun (Fin 6) ℂ)
      (basisFromUnitary phasePermutation phasePermutation_unitary) = phasePermutation ∧
    inner ℂ
      (basisFromUnitary (1 : Matrix (Fin 6) (Fin 6) ℂ) (one_mem _) 1)
      (basisFromUnitary phasePermutation phasePermutation_unitary 0) = Complex.I := by
  refine ⟨basis_from_unitary_coordinates _ _, ?_⟩
  rw [basis_from_unitary_inner]
  norm_num [phasePermutation, Equiv.Perm.permMatrix, PEquiv.toMatrix, Equiv.toPEquiv]

/-- The actual inverse construction is callable on the empty space too. -/
example : basisCoordinateMatrix (EuclideanSpace.basisFun (Fin 0) ℂ)
    (basisFromUnitary (1 : Matrix (Fin 0) (Fin 0) ℂ) (one_mem _)) = 1 :=
  basis_from_unitary_coordinates _ _

/-- Bind the complete actual-H projected identity without assuming its cross relation. -/
example : ∀ (H : Matrix (Fin 6) (Fin 6) ℂ)
    (B0 : Matrix (Fin 2) (Fin 4) ℂ) (C0 : Matrix (Fin 4) (Fin 2) ℂ)
    (KB KC GC : Matrix (Fin 4) (Fin 2) ℂ),
    Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) →
    H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) →
    B0 * KB = 0 →
    GC * C0ᴴ = (1 : Matrix (Fin 4) (Fin 4) ℂ) - KC * KCᴴ →
    let E := completionBlockE H
    let B := completionBlockB H
    let C := completionBlockC H
    let D := completionBlockD H
    let dB := B - B0
    let dC := C - C0
    let P := (1 : Matrix (Fin 4) (Fin 4) ℂ) - KC * KCᴴ
    P * D * KB = GC * (-(Eᴴ * dB) - dCᴴ * D) * KB :=
  @completion_center_projected_identity

private noncomputable def doubleSwapH : Matrix (Fin 6) (Fin 6) ℂ :=
  (Real.sqrt 6 : ℝ) •
    ((Equiv.swap (0 : Fin 6) 2) * (Equiv.swap (1 : Fin 6) 3)).permMatrix ℂ

private def frame (offset : ℕ) : Matrix (Fin 4) (Fin 2) ℂ :=
  fun i j => if i.val = offset + j.val then 1 else 0

private theorem doubleSwap_grams :
    doubleSwapHᴴ * doubleSwapH = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) ∧
    doubleSwapH * doubleSwapHᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  let σ := (Equiv.swap (0 : Fin 6) 2) * (Equiv.swap (1 : Fin 6) 3)
  have hColumn : (σ.permMatrix ℂ)ᴴ * σ.permMatrix ℂ = 1 := by
    rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
    simp
  have hRow : σ.permMatrix ℂ * (σ.permMatrix ℂ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
    simp
  have hSqrt : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  constructor
  all_goals
    change _ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)
    simp only [doubleSwapH, Matrix.conjTranspose_smul, star_trivial,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hSqrt]
  · exact congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => (6 : ℝ) • M) hColumn
  · exact congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => (6 : ℝ) • M) hRow

private theorem frame_projection :
    frame 2 * (frame 2)ᴴ = 1 - frame 0 * (frame 0)ᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [frame, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.sub_apply, Matrix.one_apply, Fin.sum_univ_two,
      Fin.ext_iff, -Fin.val_eq_zero_iff]

/-- A genuine six-dimensional matrix yields a nonzero projected term.
The generic rectangular centers here are not claimed to be accepted seeds. -/
example :
    (1 - frame 0 * (frame 0)ᴴ) * completionBlockD doubleSwapH * frame 2 =
      frame 2 * (-((completionBlockE doubleSwapH)ᴴ *
        (completionBlockB doubleSwapH - 0)) -
        (completionBlockC doubleSwapH - frame 2)ᴴ * completionBlockD doubleSwapH) * frame 2 ∧
    (((1 - frame 0 * (frame 0)ᴴ) * completionBlockD doubleSwapH * frame 2) :
      Matrix (Fin 4) (Fin 2) ℂ) 2 0 =
      (Real.sqrt 6 : ℂ) ∧
    (Real.sqrt 6 : ℂ) ≠ 0 := by
  refine ⟨completion_center_projected_identity doubleSwapH 0 (frame 2)
    (frame 2) (frame 0) (frame 2) doubleSwap_grams.1 doubleSwap_grams.2
      (by simp) frame_projection, ?_, ?_⟩
  · norm_num [frame, completionBlockD, doubleSwapH, Equiv.Perm.permMatrix,
      PEquiv.toMatrix, Equiv.toPEquiv, Equiv.Perm.mul_apply,
      Equiv.swap_apply_def, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.sub_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.sum_univ_four,
      Fin.ext_iff, Fin.val_natAdd, Fin.coe_ofNat_eq_mod, -Fin.val_eq_zero_iff]
  · exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne'

/-- The zero kernel boundary is consumed through the actual projected theorem. -/
example :
    (1 - frame 0 * (frame 0)ᴴ) * completionBlockD doubleSwapH *
        (0 : Matrix (Fin 4) (Fin 2) ℂ) = 0 := by
  have h := completion_center_projected_identity doubleSwapH 0 (frame 2)
    0 (frame 0) (frame 2) doubleSwap_grams.1 doubleSwap_grams.2
    (by simp) frame_projection
  exact h.trans (Matrix.mul_zero _)


/-- Matching the actual centers makes both displacements zero, and the theorem
then proves the projected term is zero for a genuine nonzero kernel frame. -/
example :
    (1 - frame 2 * (frame 2)ᴴ) * completionBlockD doubleSwapH * frame 2 = 0 := by
  have hKernel : completionBlockB doubleSwapH * frame 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [frame, completionBlockB, doubleSwapH, Equiv.Perm.permMatrix,
        PEquiv.toMatrix, Equiv.toPEquiv, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
        Matrix.mul_apply, Fin.sum_univ_four, Fin.ext_iff,
        Fin.val_castAdd, Fin.val_natAdd, Fin.coe_ofNat_eq_mod, -Fin.val_eq_zero_iff]
  have hSqrt : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  have hScale : (Real.sqrt 6 : ℂ) / 6 * (Real.sqrt 6 : ℂ) = 1 := by
    have hComplex : (Real.sqrt 6 : ℂ) * (Real.sqrt 6 : ℂ) = 6 := by
      exact_mod_cast hSqrt
    calc
      _ = ((Real.sqrt 6 : ℂ) * (Real.sqrt 6 : ℂ)) / 6 := by ring
      _ = 1 := by rw [hComplex]; norm_num
  have hProjection :
      ((Real.sqrt 6 / 6 : ℝ) • frame 0) * (completionBlockC doubleSwapH)ᴴ =
        (1 : Matrix (Fin 4) (Fin 4) ℂ) - frame 2 * (frame 2)ᴴ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [frame, completionBlockC, doubleSwapH, Equiv.Perm.permMatrix,
        PEquiv.toMatrix, Equiv.toPEquiv, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sub_apply,
        Matrix.one_apply, Fin.sum_univ_two, Fin.ext_iff,
        Fin.val_castAdd, Fin.val_natAdd, Fin.coe_ofNat_eq_mod, -Fin.val_eq_zero_iff,
        ← Complex.ofReal_mul, hScale]
  have h := completion_center_projected_identity doubleSwapH
    (completionBlockB doubleSwapH) (completionBlockC doubleSwapH)
    (frame 2) (frame 2) ((Real.sqrt 6 / 6 : ℝ) • frame 0)
    doubleSwap_grams.1 doubleSwap_grams.2 hKernel hProjection
  dsimp only at h
  rw [sub_self, sub_self, Matrix.mul_zero, neg_zero, Matrix.conjTranspose_zero,
    Matrix.zero_mul, sub_self, Matrix.mul_zero, Matrix.zero_mul] at h
  exact h

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.basis_from_unitary_coordinates
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.basis_from_unitary_inner
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.unitary_three_mub_basis_realization
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.completion_center_projected_identity

end QuantumAlgorithm.Tests.MUB6CompletionBridgeRegression
