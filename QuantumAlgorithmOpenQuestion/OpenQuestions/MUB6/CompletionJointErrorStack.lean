import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.CompletionLowerRowsOperatorNorm
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.FrobeniusOperatorProduct
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Algebra.BigOperators.Fin
open QuantumAlgorithm.Concepts.SketchSpectral.EvenSvtCore
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb

set_option autoImplicit false

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace QuantumAlgorithm.OpenQuestions.MUB6

/-- The two adjoint errors form one actual six-row stack. Its product with
the actual lower rows has the exact joint `sqrt 6` Frobenius bound. -/
theorem completion_joint_error_stack_bound
    (H : Matrix (Fin 6) (Fin 6) ℂ)
    (dE : Matrix (Fin 2) (Fin 2) ℂ)
    (dB : Matrix (Fin 2) (Fin 4) ℂ)
    (hRow : H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)) :
    let R : Matrix (Fin 4) (Fin 6) ℂ :=
      H.submatrix (Fin.natAdd 2) id
    let T : Matrix (Fin 6) (Fin 2) ℂ :=
      (Matrix.fromRows dEᴴ dBᴴ).submatrix
        (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6).symm id
    R * T = completionBlockC H * dEᴴ + completionBlockD H * dBᴴ ∧
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius T ^ 2 =
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dE ^ 2 +
          QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dB ^ 2 ∧
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (completionBlockC H * dEᴴ + completionBlockD H * dBᴴ) ≤
          Real.sqrt 6 * Real.sqrt
            (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dE ^ 2 +
              QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dB ^ 2) := by
  let R : Matrix (Fin 4) (Fin 6) ℂ := H.submatrix (Fin.natAdd 2) id
  let T : Matrix (Fin 6) (Fin 2) ℂ :=
    (Matrix.fromRows dEᴴ dBᴴ).submatrix
      (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6).symm id
  change R * T = completionBlockC H * dEᴴ + completionBlockD H * dBᴴ ∧
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius T ^ 2 =
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dE ^ 2 +
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dB ^ 2 ∧
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (completionBlockC H * dEᴴ + completionBlockD H * dBᴴ) ≤
        Real.sqrt 6 * Real.sqrt
          (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dE ^ 2 +
            QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dB ^ 2)
  have hTLeft (i : Fin 2) (j : Fin 2) :
      T (Fin.castAdd 4 i) j = dEᴴ i j := by
    have hIndex : (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6).symm
        (Fin.castAdd 4 i) = Sum.inl i :=
      (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6).symm_apply_apply (Sum.inl i)
    change (Matrix.fromRows dEᴴ dBᴴ)
      ((finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6).symm (Fin.castAdd 4 i)) j = dEᴴ i j
    rw [hIndex]
    rfl
  have hTRight (i : Fin 4) (j : Fin 2) :
      T (Fin.natAdd 2 i) j = dBᴴ i j := by
    have hIndex : (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6).symm
        (Fin.natAdd 2 i) = Sum.inr i :=
      (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6).symm_apply_apply (Sum.inr i)
    change (Matrix.fromRows dEᴴ dBᴴ)
      ((finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6).symm (Fin.natAdd 2 i)) j = dBᴴ i j
    rw [hIndex]
    rfl
  have hProduct :
      R * T = completionBlockC H * dEᴴ + completionBlockD H * dBᴴ := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.add_apply, R,
      completionBlockC, completionBlockD, Matrix.submatrix_apply, id_eq]
    rw [Fin.sum_univ_add (a := 2) (b := 4)]
    simp only [hTLeft, hTRight]
  have hStackSq : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius T ^ 2 =
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dE ^ 2 +
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dB ^ 2 := by
    rw [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq T,
      Fin.sum_univ_add (a := 2) (b := 4)]
    simp only [hTLeft, hTRight]
    rw [← QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq dEᴴ,
      ← QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq dBᴴ,
      QuantumAlgorithm.Concepts.SketchSpectral.EvenSvtCore.frobenius_adjoint_eq,
      QuantumAlgorithm.Concepts.SketchSpectral.EvenSvtCore.frobenius_adjoint_eq]
  have hStackNorm : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius T =
      Real.sqrt (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dE ^ 2 +
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dB ^ 2) :=
    (Real.sqrt_sq (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg T)).symm.trans
      (congrArg Real.sqrt hStackSq)
  have hRNorm : ‖R‖ = Real.sqrt 6 :=
    (completion_lower_rows_operator_norm H hRow).2
  have hBound : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (completionBlockC H * dEᴴ + completionBlockD H * dBᴴ) ≤
        Real.sqrt 6 * Real.sqrt
          (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dE ^ 2 +
            QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dB ^ 2) := by
    calc
      _ = QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (R * T) := by rw [hProduct]
      _ ≤ ‖R‖ * QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius T :=
        (frobenius_operator_mul_bounds R T).1
      _ = _ := by rw [hRNorm, hStackNorm]
  exact ⟨hProduct, hStackSq, hBound⟩

end QuantumAlgorithm.OpenQuestions.MUB6
