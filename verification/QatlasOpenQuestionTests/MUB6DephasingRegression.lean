import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.FourBasisDephasing
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

open scoped Matrix
open QuantumAlgorithm.OpenQuestions.MUB6

namespace QuantumAlgorithm.Tests.MUB6DephasingRegression

/-- Complete deterministic four-basis contract, in the pinned conjugation notation. -/
example : ∀ (b : Fin 4 → Basis6), BasisMUBFamily b →
  let A : Fin 4 → Matrix (Fin 6) (Fin 6) ℂ :=
    fun r => basisCoordinateMatrix (b 0) (b r)
  let H0 : Matrix (Fin 6) (Fin 6) ℂ := (Real.sqrt 6 : ℝ) • A 1
  let rho : Fin 6 → ℂ := fun i => (starRingEnd ℂ) (H0 i 0)
  let kappa : Fin 6 → ℂ := fun j => H0 0 0 * (starRingEnd ℂ) (H0 0 j)
  let L := Matrix.diagonal rho
  let R := Matrix.diagonal kappa
  let C : Fin 4 → Matrix (Fin 6) (Fin 6) ℂ :=
    fun r => if r = 0 then Lᴴ else if r = 1 then R else 1
  let U : Fin 4 → Matrix (Fin 6) (Fin 6) ℂ := fun r => L * A r * C r
  let H := L * H0 * R
  Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) ∧
  H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) ∧
  (∀ i j, Complex.normSq (H i j) = 1) ∧
  (∀ j, H 0 j = 1) ∧ (∀ i, H i 0 = 1) ∧
  U 0 = 1 ∧ H = (Real.sqrt 6 : ℝ) • U 1 ∧
  (∀ r, U r ∈ Matrix.unitaryGroup (Fin 6) ℂ) ∧
  (∀ r s, r ≠ s → ∀ i j,
    Complex.normSq (((U r)ᴴ * U s) i j) = (1 / 6 : ℝ)) ∧
  ∃ b' : Fin 4 → Basis6,
    BasisMUBFamily b' ∧
    b' 0 = EuclideanSpace.basisFun (Fin 6) ℂ ∧
    (∀ r, basisCoordinateMatrix (EuclideanSpace.basisFun (Fin 6) ℂ) (b' r) = U r) := @four_basis_dephased_hadamard_representation

/-- Consume an arbitrary original four-basis family back into a genuine
four-basis extension with a standard first basis and its dephased second matrix. -/
example (b : Fin 4 → Basis6) (hb : BasisMUBFamily b) :
    ∃ (H : Matrix (Fin 6) (Fin 6) ℂ) (b' : Fin 4 → Basis6),
      Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) ∧
      H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) ∧
      (∀ i j, Complex.normSq (H i j) = 1) ∧
      (∀ j, H 0 j = 1) ∧ (∀ i, H i 0 = 1) ∧
      BasisMUBFamily b' ∧ b' 0 = EuclideanSpace.basisFun (Fin 6) ℂ ∧
      H = (Real.sqrt 6 : ℝ) •
        basisCoordinateMatrix (EuclideanSpace.basisFun (Fin 6) ℂ) (b' 1) := by
  rcases four_basis_dephased_hadamard_representation b hb with
    ⟨hColumn, hRow, hEntry, hFirstRow, hFirstColumn, _, hH, _, _,
      b', hFamily, hStandard, hCoords⟩
  refine ⟨_, b', hColumn, hRow, hEntry, hFirstRow, hFirstColumn,
    hFamily, hStandard, ?_⟩
  rw [hCoords]
  exact hH

/-- Generic gauge retains every ordered pair and permits empty dimensions. -/
example : ∀ {n d : ℕ}
  (A : Fin n → Matrix (Fin d) (Fin d) ℂ)
  (rho : Fin d → ℂ) (k : Fin n → Fin d → ℂ),
  (∀ i, Complex.normSq (rho i) = 1) →
  (∀ r j, Complex.normSq (k r j) = 1) →
  let U : Fin n → Matrix (Fin d) (Fin d) ℂ :=
    fun r => Matrix.diagonal rho * A r * Matrix.diagonal (k r)
  (∀ r, A r ∈ Matrix.unitaryGroup (Fin d) ℂ →
    U r ∈ Matrix.unitaryGroup (Fin d) ℂ) ∧
  (∀ r s i j,
    Complex.normSq (((U r)ᴴ * U s) i j) =
      Complex.normSq (((A r)ᴴ * A s) i j)) := @common_phase_gauge_normSq

private def A (r : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if r = 0 then 1 else (Equiv.swap (0 : Fin 2) 1).permMatrix ℂ

private def rho : Fin 2 → ℂ := ![Complex.I, 1]
private def k (r : Fin 2) : Fin 2 → ℂ :=
  if r = 0 then ![1, 1] else ![Complex.I, -Complex.I]
private noncomputable def U (r : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal rho * A r * Matrix.diagonal (k r)

private theorem rho_phase (i : Fin 2) : Complex.normSq (rho i) = 1 := by
  fin_cases i <;> norm_num [rho]

private theorem k_phase (r j : Fin 2) : Complex.normSq (k r j) = 1 := by
  fin_cases r <;> fin_cases j <;> norm_num [k]

private theorem A_unitary (r : Fin 2) : A r ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  by_cases hr : r = 0
  · simp [A, hr]
  · simp only [A, hr, if_false]
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
    simp

/-- Genuine complex gauges change overlap phase while retaining its squared modulus. -/
example :
    (∀ r, U r ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
    (∀ r s i j, Complex.normSq (((U r)ᴴ * U s) i j) =
      Complex.normSq (((A r)ᴴ * A s) i j)) ∧
    U 0 0 0 = Complex.I ∧
    ((U 0)ᴴ * U 1) 0 1 = -Complex.I ∧
    ((A 0)ᴴ * A 1) 0 1 = 1 := by
  have h := common_phase_gauge_normSq A rho k rho_phase k_phase
  refine ⟨fun r => h.1 r (A_unitary r), h.2, ?_, ?_, ?_⟩
  all_goals
    norm_num [U, A, rho, k, Matrix.diagonal_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two,
      Equiv.Perm.permMatrix, PEquiv.toMatrix, Equiv.toPEquiv]

/-- The generic theorem is actually callable with both empty families and spaces. -/
example :
    let V : Fin 0 → Matrix (Fin 0) (Fin 0) ℂ := fun _ =>
      Matrix.diagonal (fun _ => (1 : ℂ)) * 1 * Matrix.diagonal (fun _ => (1 : ℂ))
    (∀ r, (1 : Matrix (Fin 0) (Fin 0) ℂ) ∈ Matrix.unitaryGroup (Fin 0) ℂ →
      V r ∈ Matrix.unitaryGroup (Fin 0) ℂ) ∧
    (∀ r s (i j : Fin 0), Complex.normSq (((V r)ᴴ * V s) i j) =
      Complex.normSq (((1 : Matrix (Fin 0) (Fin 0) ℂ)ᴴ * (1 : Matrix (Fin 0) (Fin 0) ℂ)) i j)) :=
  common_phase_gauge_normSq
    (fun _ : Fin 0 => (1 : Matrix (Fin 0) (Fin 0) ℂ))
    (fun _ => (1 : ℂ)) (fun _ _ => (1 : ℂ)) (by intro i; norm_num)
    (by intro r j; norm_num)

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.common_phase_gauge_normSq
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.four_basis_dephased_hadamard_representation

end QuantumAlgorithm.Tests.MUB6DephasingRegression
