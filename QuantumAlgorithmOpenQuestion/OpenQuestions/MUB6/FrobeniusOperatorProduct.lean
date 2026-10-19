import QuantumAlgorithmDev.Papers.SamplingBasedSublinearLowRankMatrixArithmeticFrameworkForDequantizingQuantumMachineLearning2019.EvenSVTFrobeniusCore

set_option autoImplicit false

open scoped Matrix.Norms.L2Operator

namespace QuantumAlgorithm.OpenQuestions.MUB6

/-- The two mixed operator/Frobenius product bounds for actual finite
rectangular matrices, including empty index sets. -/
theorem frobenius_operator_mul_bounds {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin n) (Fin p) ℂ) :
    QuantumAlgorithm.spectralFrobenius (A * B) ≤
        ‖A‖ * QuantumAlgorithm.spectralFrobenius B ∧
      QuantumAlgorithm.spectralFrobenius (A * B) ≤
        QuantumAlgorithm.spectralFrobenius A * ‖B‖ :=
  QuantumAlgorithm.Papers.SamplingBasedLowRank2019.frobenius_operator_product_bounds A B

end QuantumAlgorithm.OpenQuestions.MUB6
