import QuantumAlgorithm.Concepts.SketchSpectral.EvenSvtCore.EvenSVTFrobeniusCoreSamp.EvenSVTFrobeniusCore
open QuantumAlgorithm.Concepts.SketchSpectral.EvenSvtCore
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb

set_option autoImplicit false

open scoped Matrix.Norms.L2Operator

namespace QuantumAlgorithm.OpenQuestions.MUB6

/-- The two mixed operator/Frobenius product bounds for actual finite
rectangular matrices, including empty index sets. -/
theorem frobenius_operator_mul_bounds {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin n) (Fin p) ℂ) :
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (A * B) ≤
        ‖A‖ * QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius B ∧
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (A * B) ≤
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius A * ‖B‖ :=
  QuantumAlgorithm.Concepts.SketchSpectral.EvenSvtCore.frobenius_operator_product_bounds A B

end QuantumAlgorithm.OpenQuestions.MUB6
