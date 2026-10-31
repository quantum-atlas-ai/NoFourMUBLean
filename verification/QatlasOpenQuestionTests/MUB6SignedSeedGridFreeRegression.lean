import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SignedSeedGridFreeCenters
import QatlasOpenQuestionTests.MUB6SignedSeedNonzeroRegression
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb

set_option autoImplicit false
set_option warningAsError true
open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace QuantumAlgorithm.Tests.MUB6SignedSeedGridFree

open QuantumAlgorithm.OpenQuestions.MUB6
open QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed

/-- Full binders: a genuine six-dimensional Hadamard source in the closed
nonzero-width ball admits the stricter direct-polar eight-center cover. -/
example (H : Matrix (Fin 6) (Fin 6) ℂ) (s : Fin 9 → ℝ)
    (hFlat : ∀ i j, Complex.normSq (H i j)=1)
    (hColumn : Hᴴ*H=(6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hRow : H*Hᴴ=(6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hEnergy : (∑ k,s k^2) ≤ (1/32 : ℝ)^2)
    (hE : completionBlockE H = seedBlockE
      ((-1 : ℂ)*Complex.exp (Complex.I*(s 0 : ℂ))))
    (hB : completionBlockB H = seedBlockB (fun j : Fin 4 => signs j*
      Complex.exp (Complex.I*(s (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC H = seedBlockC (fun i : Fin 4 => signs i*
      Complex.exp (Complex.I*(s (Fin.natAdd 4 i).succ : ℂ)))) :
    ∃ b : Fin 2 → Fin 2 → Bool, goodSigns b=true ∧
      vertex b ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (completionBlockD H-comparison (vertex b))<1/4 :=
  actual_source_grid_free_eight_centers H s hFlat hColumn hRow
    hEnergy hE hB hC

/-- A real nonzero phase displacement survives the new cover. -/
example : ∃ b : Fin 2 → Fin 2 → Bool, goodSigns b=true ∧
    vertex b ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (completionBlockD (MUB6SignedSeedNonzero.H (radianPhase (1/64))) -
        comparison (vertex b)) < 1/4 := by
  have hz := phase_normSq (1/64)
  exact actual_source_grid_free_eight_centers
    (MUB6SignedSeedNonzero.H (radianPhase (1/64)))
    (MUB6SignedSeedNonzero.displacement (1/64))
    (MUB6SignedSeedNonzero.H_flat _ hz)
    (MUB6SignedSeedNonzero.H_column_gram _ hz)
    (MUB6SignedSeedNonzero.H_row_gram _ hz)
    (by rw [MUB6SignedSeedNonzero.displacement_energy]; norm_num)
    (MUB6SignedSeedNonzero.E_match _) (MUB6SignedSeedNonzero.B_match _)
    (MUB6SignedSeedNonzero.C_match _)

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed.grid_free_polar_close
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed.sharp_scalar_rounding
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed.actual_source_grid_free_eight_centers

end QuantumAlgorithm.Tests.MUB6SignedSeedGridFree
