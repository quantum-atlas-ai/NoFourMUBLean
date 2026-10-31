import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SignedSeedFiniteSourceCover
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb

/-! Absorption binds both existing source-cover endpoints at their complete
input types. This adds no exclusion claim and preserves nonzero fixtures. -/
set_option autoImplicit false
set_option warningAsError true
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open QuantumAlgorithm.OpenQuestions.MUB6
open QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed

section FullSourceContracts
variable (H : Matrix (Fin 6) (Fin 6) ℂ) (s : Fin 9 → ℝ)
    (hFlat : ∀ i j, Complex.normSq (H i j) = 1)
    (hColumn : Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hRow : H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hEnergy : (∑ k, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hE : completionBlockE H = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ))))
    (hB : completionBlockB H = seedBlockB (fun j : Fin 4 => signs j *
      Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC H = seedBlockC (fun i : Fin 4 => signs i *
      Complex.exp (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ))))

example : ∃ ja : Fin 128, ∃ jt : Fin 64, ∃ jb jc : Fin 256,
    24 ≤ jt.val ∧ jt.val ≤ 39 ∧
    let U := unitaryRadianMatrix
      (2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / 256)) (mixAngle jt)
      (2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / 256))
      (2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / 256))
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockD H - comparison U) < 1 / 8 :=
  actual_source_covered_by_surviving_cells H s hFlat hColumn hRow hEnergy hE hB hC

example : ∃ b : Fin 2 → Fin 2 → Bool, goodSigns b = true ∧
    vertex b ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockD H - comparison (vertex b))
      ≤ (8 + 17 * Real.sqrt 6) / 64 :=
  actual_source_covered_by_eight_centers H s hFlat hColumn hRow hEnergy hE hB hC

end FullSourceContracts

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed.actual_source_covered_by_surviving_cells
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed.actual_source_covered_by_eight_centers
