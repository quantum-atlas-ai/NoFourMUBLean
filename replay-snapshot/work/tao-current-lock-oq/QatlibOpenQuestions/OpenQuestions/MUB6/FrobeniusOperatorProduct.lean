module

public import Qatlib.Concepts.SketchSpectral.EvenSvtCore.EvenSVTFrobeniusCoreSamp

@[expose] public section

open Qatlib.Concepts.SketchSpectral.EvenSvtCore
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb

set_option autoImplicit false

open scoped Matrix.Norms.L2Operator

namespace QatlibDev.OpenQuestions.MUB6

/-- The two mixed operator/Frobenius product bounds for actual finite
rectangular matrices, including empty index sets. -/
theorem frobenius_operator_mul_bounds {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin n) (Fin p) ℂ) :
    Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (A * B) ≤
        ‖A‖ * Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius B ∧
      Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (A * B) ≤
        Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius A * ‖B‖ :=
  Qatlib.Concepts.SketchSpectral.EvenSvtCore.frobenius_operator_product_bounds A B

end QatlibDev.OpenQuestions.MUB6
