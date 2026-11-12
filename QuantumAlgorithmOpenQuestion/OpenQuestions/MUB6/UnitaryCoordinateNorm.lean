import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.UnitaryCoordinates
import Qatlib.Concepts.SpectralSketch.SpectrumPerturb.OrderedSpectralPerturbation
import Mathlib.Data.Fintype.BigOperators
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb

set_option autoImplicit false

open scoped BigOperators

namespace QatlibDev.OpenQuestions.MUB6

/-- The four complex Euclidean coordinates carry exactly the explicit
entrywise Frobenius norm, independently of any matrix norm instance. -/
theorem unitary_coordinates_norm (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖unitaryCoordinates A‖ = Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius A := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg A)).mp
  rw [EuclideanSpace.norm_sq_eq, Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq]
  change
    (∑ ij : Fin 2 × Fin 2, ‖A ij.1 ij.2‖ ^ 2) =
      ∑ i : Fin 2, ∑ j : Fin 2, Complex.normSq (A i j)
  simp only [Complex.sq_norm, Fintype.sum_prod_type]

end QatlibDev.OpenQuestions.MUB6
