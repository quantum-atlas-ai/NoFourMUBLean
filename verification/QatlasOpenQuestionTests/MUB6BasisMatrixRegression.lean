import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.BasisMatrixBridge
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.FrobeniusOperatorProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
open QuantumAlgorithm.Concepts.SketchSpectral.EvenSvtCore
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb

set_option autoImplicit false
set_option warningAsError true

open scoped Matrix Matrix.Norms.L2Operator BigOperators
open QuantumAlgorithm.OpenQuestions.MUB6

namespace QuantumAlgorithm.Tests.MUB6BasisMatrixRegression

/-- Bind the entire original four-basis representation contract. -/
example : ∀ (b : Fin 4 → Basis6), BasisMUBFamily b →
    let A : Fin 4 → Matrix (Fin 6) (Fin 6) ℂ :=
      fun r => basisCoordinateMatrix (b 0) (b r)
    A 0 = 1 ∧ (∀ r, A r ∈ Matrix.unitaryGroup (Fin 6) ℂ) ∧
      (∀ r s, r ≠ s → ∀ i j,
        Complex.normSq (((A r)ᴴ * A s) i j) = (1 / 6 : ℝ)) :=
  @basis_mub_common_matrix_representation

/-- Bind the exact overlap bridge, including the empty-dimensional case. -/
example : ∀ {d : ℕ} (a b c : OrthonormalBasis
    (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) (i j : Fin d),
    ((basisCoordinateMatrix a b)ᴴ * basisCoordinateMatrix a c) i j =
      inner ℂ (b i) (c j) := @basis_coordinate_overlap

/-- Consumers return both whole Gram identities and original unbiased entries. -/
example (b : Fin 4 → Basis6) (hb : BasisMUBFamily b) :
    let A : Fin 4 → Matrix (Fin 6) (Fin 6) ℂ :=
      fun r => basisCoordinateMatrix (b 0) (b r)
    A 0 = 1 ∧
      (∀ r, (A r)ᴴ * A r = 1 ∧ A r * (A r)ᴴ = 1) ∧
      (∀ i j, Complex.normSq (((A 1)ᴴ * A 3) i j) = (1 / 6 : ℝ)) := by
  have h := basis_mub_common_matrix_representation b hb
  refine ⟨h.1, ?_, h.2.2 1 3 (by decide)⟩
  intro r
  exact ⟨(Matrix.mem_unitaryGroup_iff').mp (h.2.1 r),
    (Matrix.mem_unitaryGroup_iff).mp (h.2.1 r)⟩

/-- Reindexing the full standard basis produces an off-diagonal exact overlap. -/
example :
    let a := EuclideanSpace.basisFun (Fin 6) ℂ
    let b := a.reindex (Equiv.swap (0 : Fin 6) 1)
    ((basisCoordinateMatrix a b)ᴴ * basisCoordinateMatrix a a) 1 0 = 1 ∧
    ((basisCoordinateMatrix a b)ᴴ * basisCoordinateMatrix a a) 0 0 = 0 := by
  dsimp only
  constructor
  all_goals
    rw [basis_coordinate_overlap, OrthonormalBasis.reindex_apply,
      OrthonormalBasis.inner_eq_ite]
    norm_num [Equiv.swap_apply_def]

/-- A genuine complete zero-dimensional basis is permitted by the generic helper. -/
example :
    let a := EuclideanSpace.basisFun (Fin 0) ℂ
    (basisCoordinateMatrix a a)ᴴ * basisCoordinateMatrix a a = 1 := by
  dsimp only
  ext i
  exact Fin.elim0 i

/-- Bind both mixed bounds with the L2 operator norm instance. -/
example : ∀ {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin p) ℂ),
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (A * B) ≤
        ‖A‖ * QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius B ∧
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (A * B) ≤
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius A * ‖B‖ :=
  @frobenius_operator_mul_bounds

/-- The public paper interface is the actual source of the finite consumer. -/
example : ∀ {O I J : Type} [Fintype O] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A : Matrix O I ℂ) (B : Matrix I J ℂ),
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (A * B) ≤
        ‖A‖ * QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius B ∧
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (A * B) ≤
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius A * ‖B‖ :=
  @QuantumAlgorithm.Concepts.SketchSpectral.EvenSvtCore.frobenius_operator_product_bounds

private def productRegressionA : Matrix (Fin 2) (Fin 3) ℂ :=
  fun i j => if i.val = 0 ∧ j.val = 0 then 1 + Complex.I else 0

private def productRegressionB : Matrix (Fin 3) (Fin 4) ℂ :=
  fun i j => if i.val = 0 ∧ j.val = 0 then 1 - Complex.I else 0

/-- Rectangular nonreal rank-one inputs attain both mixed bounds. The operator
norm products are recovered from actual theorem bounds and op≤Frobenius. -/
example :
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (productRegressionA * productRegressionB) = 2 ∧
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (productRegressionA * productRegressionB) =
      ‖productRegressionA‖ * QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius productRegressionB ∧
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (productRegressionA * productRegressionB) =
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius productRegressionA * ‖productRegressionB‖ := by
  have hA : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius productRegressionA ^ 2 = 2 := by
    simp [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq, productRegressionA,
      Fin.sum_univ_two, Fin.sum_univ_three, Complex.normSq_apply, -Fin.val_eq_zero_iff]; norm_num
  have hB : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius productRegressionB ^ 2 = 2 := by
    simp [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq, productRegressionB,
      Fin.sum_univ_three, Fin.sum_univ_four, Complex.normSq_apply, -Fin.val_eq_zero_iff]; norm_num
  have hAB : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (productRegressionA * productRegressionB) ^ 2 = 4 := by
    simp [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq, productRegressionA,
      productRegressionB, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_three, Fin.sum_univ_four, Complex.normSq_apply, -Fin.val_eq_zero_iff]; norm_num
  have hNonnegA := QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg productRegressionA
  have hNonnegB := QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg productRegressionB
  have hActual : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (productRegressionA * productRegressionB) = 2 := by
    have hN := QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg
      (productRegressionA * productRegressionB)
    nlinarith
  have hProduct : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius productRegressionA *
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius productRegressionB = 2 := by
    have hEqual : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius productRegressionA =
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius productRegressionB := by nlinarith
    rw [hEqual, ← pow_two, hB]
  have h := frobenius_operator_mul_bounds productRegressionA productRegressionB
  refine ⟨hActual, le_antisymm h.1 ?_, le_antisymm h.2 ?_⟩
  · exact (mul_le_mul_of_nonneg_right
      (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectral_operator_norm_le_frobenius productRegressionA)
      hNonnegB).trans_eq (hProduct.trans hActual.symm)
  · exact (mul_le_mul_of_nonneg_left
      (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectral_operator_norm_le_frobenius productRegressionB)
      hNonnegA).trans_eq (hProduct.trans hActual.symm)

/-- Both bounds remain callable when the contraction dimension is empty. -/
example (A : Matrix (Fin 2) (Fin 0) ℂ) (B : Matrix (Fin 0) (Fin 3) ℂ) :
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (A * B) ≤
      ‖A‖ * QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius B ∧
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (A * B) ≤
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius A * ‖B‖ :=
  frobenius_operator_mul_bounds A B

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.basis_coordinate_overlap
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.basis_mub_common_matrix_representation
#print axioms QuantumAlgorithm.Concepts.SketchSpectral.EvenSvtCore.frobenius_operator_product_bounds
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.frobenius_operator_mul_bounds

end QuantumAlgorithm.Tests.MUB6BasisMatrixRegression
