import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SignedSeedGridFreeFullMatrix
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SignedSeedCenterFourier
import QatlasOpenQuestionTests.MUB6SignedSeedNonzeroRegression
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb
open QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck
open QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis

set_option autoImplicit false
set_option warningAsError true
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace QuantumAlgorithm.Tests.MUB6SignedSeedFullMatrix

open QuantumAlgorithm.OpenQuestions.MUB6
open QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed

/-- Full binders: 6×6 block Frobenius square identity. -/
example (M : Matrix (Fin 6) (Fin 6) ℂ) :
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius M ^ 2 =
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockE M) ^ 2 +
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockB M) ^ 2 +
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockC M) ^ 2 +
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockD M) ^ 2 :=
  completion_block_frobenius_sq M

/-- Full binders: sharpened lower-block bound `< 637569 / 26214400 < (161 / 1024)^2`. -/
example (H : Matrix (Fin 6) (Fin 6) ℂ) (s : Fin 9 → ℝ)
    (hFlat : ∀ i j, Complex.normSq (H i j) = 1)
    (hColumn : Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hRow : H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hEnergy : (∑ k, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hE : completionBlockE H = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ))))
    (hB : completionBlockB H = seedBlockB (fun j : Fin 4 => signs j *
      Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC H = seedBlockC (fun i : Fin 4 => signs i *
      Complex.exp (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ)))) :
    ∃ b : Fin 2 → Fin 2 → Bool, goodSigns b = true ∧
      vertex b ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockE H - seedBlockE (-1)) ^ 2 +
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockB H - seedBlockB signs) ^ 2 +
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockC H - seedBlockC signs) ^ 2 ≤
          (1 / 32 : ℝ) ^ 2) ∧
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (completionBlockD H - comparison (vertex b)) ^ 2 < 637569 / 26214400 ∧
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (completionBlockD H - comparison (vertex b)) ^ 2 < (161 / 1024 : ℝ) ^ 2 ∧
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (completionBlockD H - comparison (vertex b)) < 161 / 1024 :=
  actual_source_grid_free_lower_block_sharp H s hFlat hColumn hRow
    hEnergy hE hB hC

/-- Full binders: full 6×6 grid-free Hadamard distance `< 1/6`. -/
example (H : Matrix (Fin 6) (Fin 6) ℂ) (s : Fin 9 → ℝ)
    (hFlat : ∀ i j, Complex.normSq (H i j) = 1)
    (hColumn : Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hRow : H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hEnergy : (∑ k, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hE : completionBlockE H = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ))))
    (hB : completionBlockB H = seedBlockB (fun j : Fin 4 => signs j *
      Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC H = seedBlockC (fun i : Fin 4 => signs i *
      Complex.exp (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ)))) :
    ∃ b : Fin 2 → Fin 2 → Bool, goodSigns b = true ∧
      vertex b ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (completionBlockD H - comparison (vertex b)) ^ 2 < 637569 / 26214400 ∧
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (H - fullCenter b) ^ 2 < 663169 / 26214400 ∧
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (H - fullCenter b) < 1 / 6 :=
  actual_source_grid_free_full_matrix H s hFlat hColumn hRow
    hEnergy hE hB hC

/-- Full binders: chord-to-cycles phase bound `< 1/36 < 3/100`. -/
example (H : Matrix (Fin 6) (Fin 6) ℂ) (b : Fin 2 → Fin 2 → Bool)
    (φ : Fin 6 → Fin 6 → ℝ)
    (hφ : ∀ i j, |φ i j| ≤ 1 / 6)
    (hPhase : ∀ i j, H i j = fullCenter b i j *
      Complex.exp (2 * Real.pi * Complex.I * (φ i j : ℂ)))
    (hDist : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (H - fullCenter b) < 1 / 6) :
    (∑ i, ∑ j, (φ i j) ^ 2) < (1 / 36 : ℝ) ^ 2 ∧
      Real.sqrt (∑ i, ∑ j, (φ i j) ^ 2) < 1 / 36 ∧
      Real.sqrt (∑ i, ∑ j, (φ i j) ^ 2) < 3 / 100 :=
  full_matrix_cycles_phase_bound H b φ hφ hPhase hDist

/-- Full binders: all eight unitary signed centers are genuine 6×6 complex Hadamard
matrices in a single permutation orbit of the sixth-root-of-unity Fourier table. -/
example (b : Fin 2 → Fin 2 → Bool) (hb : goodSigns b = true) :
    ((fullCenter b)ᴴ * fullCenter b = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) ∧
      fullCenter b * (fullCenter b)ᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) ∧
      ∀ i j, Complex.normSq (fullCenter b i j) = 1) ∧
    fullCenter b =
      (fullCenter canonicalSigns).submatrix (centerRowPerm b) (centerColPerm b) ∧
    (∀ i j, fullCenter b i j =
      zeta6 ^ (fourierRowExp (centerRowPerm b i) * fourierColExp (centerColPerm b j))) :=
  ⟨fullCenter_is_complex_hadamard b hb,
    fullCenter_eq_submatrix_canonical b hb,
    fullCenter_fourier_orbit b hb⟩

/-- Concrete nonzero-displaced Hadamard fixture consumed end-to-end by the full-matrix,
cycles-phase, and complex-Hadamard Fourier-orbit theorems. -/
example : ∃ b : Fin 2 → Fin 2 → Bool, ∃ φ : Fin 6 → Fin 6 → ℝ,
    goodSigns b = true ∧
    vertex b ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    (fullCenter b)ᴴ * fullCenter b = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) ∧
    fullCenter b * (fullCenter b)ᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) ∧
    (∀ i j, Complex.normSq (fullCenter b i j) = 1) ∧
    (∀ i j, fullCenter b i j =
      zeta6 ^ (fourierRowExp (centerRowPerm b i) * fourierColExp (centerColPerm b j))) ∧
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (MUB6SignedSeedNonzero.H (radianPhase (1 / 64)) - fullCenter b) ^ 2 <
        663169 / 26214400 ∧
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (MUB6SignedSeedNonzero.H (radianPhase (1 / 64)) - fullCenter b) < 1 / 6 ∧
    (∀ i j, |φ i j| ≤ 1 / 6) ∧
    (∀ i j, MUB6SignedSeedNonzero.H (radianPhase (1 / 64)) i j =
      fullCenter b i j * Complex.exp (2 * Real.pi * Complex.I * (φ i j : ℂ))) ∧
    (∑ i, ∑ j, (φ i j) ^ 2) < (1 / 36 : ℝ) ^ 2 ∧
    Real.sqrt (∑ i, ∑ j, (φ i j) ^ 2) < 1 / 36 ∧
    Real.sqrt (∑ i, ∑ j, (φ i j) ^ 2) < 3 / 100 := by
  have hz := phase_normSq (1 / 64)
  obtain ⟨b, φ, hgood, hunit, _, hFullSq, hFull, hφ, hPhase, hSumSq, hSqrt36, hSqrt100⟩ :=
    actual_source_grid_free_full_matrix_with_cycles_phase
      (MUB6SignedSeedNonzero.H (radianPhase (1 / 64)))
      (MUB6SignedSeedNonzero.displacement (1 / 64))
      (MUB6SignedSeedNonzero.H_flat _ hz)
      (MUB6SignedSeedNonzero.H_column_gram _ hz)
      (MUB6SignedSeedNonzero.H_row_gram _ hz)
      (by rw [MUB6SignedSeedNonzero.displacement_energy]; norm_num)
      (MUB6SignedSeedNonzero.E_match _)
      (MUB6SignedSeedNonzero.B_match _)
      (MUB6SignedSeedNonzero.C_match _)
  obtain ⟨hCol, hRow, hFlatC⟩ := fullCenter_is_complex_hadamard b hgood
  exact ⟨b, φ, hgood, hunit, hCol, hRow, hFlatC,
    fullCenter_fourier_orbit b hgood, hFullSq, hFull,
    hφ, hPhase, hSumSq, hSqrt36, hSqrt100⟩

/-- Full binders: sixth-root-of-unity Fourier entries as `MUB6Phase.phase` and
normalized columns as `MUB6Global.cycleVector`. -/
example (b : Fin 2 → Fin 2 → Bool) (hb : goodSigns b = true) (i j : Fin 6) :
    zeta6 = QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.phase (2 * Real.pi * (1 / 6)) ∧
    canonicalCenter i j =
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.phase (2 * Real.pi * canonicalCyclePhase i j) ∧
    fullCenter b i j =
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.phase (2 * Real.pi * fullCenterCyclePhase b i j) ∧
    (fun k => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard (fullCenter b) k j) =
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (fun k => fullCenterCyclePhase b k j) :=
  ⟨zeta6_eq_phase,
    canonicalCenter_eq_phase i j,
    fullCenter_eq_phase b hb i j,
    normalizeHadamard_fullCenter_eq_cycleVector b hb j⟩

/-- Full binders: cycle-phase column ball membership `MUB6Global.InBall`. -/
example (b : Fin 2 → Fin 2 → Bool) (hb : goodSigns b = true)
    (H : Matrix (Fin 6) (Fin 6) ℂ) (φ : Fin 6 → Fin 6 → ℝ) (r_φ : ℝ)
    (hPhase : ∀ i j, H i j = fullCenter b i j *
      Complex.exp (2 * Real.pi * Complex.I * (φ i j : ℂ)))
    (hSumSq : (∑ i, ∑ j, (φ i j) ^ 2) ≤ r_φ ^ 2) (j : Fin 6) :
    (fun i => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard H i j) =
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector
        (fun i => fullCenterCyclePhase b i j + φ i j) ∧
    QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall
      (fun i => fullCenterCyclePhase b i j) r_φ
      (fun i => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard H i j) :=
  ⟨normalizeHadamard_eq_perturbed_cycleVector b hb H φ hPhase j,
    normalizeHadamard_column_inBall b hb H φ r_φ hPhase hSumSq j⟩

/-- Full binders: every actual source in the closed nine-phase ball of radius `1/32`
has all six normalized columns inside `MUB6Global.InBall` of radius `1/36`. -/
example (H : Matrix (Fin 6) (Fin 6) ℂ) (s : Fin 9 → ℝ)
    (hFlat : ∀ i j, Complex.normSq (H i j) = 1)
    (hColumn : Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hRow : H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hEnergy : (∑ k, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hE : completionBlockE H = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ))))
    (hB : completionBlockB H = seedBlockB (fun j : Fin 4 => signs j *
      Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC H = seedBlockC (fun i : Fin 4 => signs i *
      Complex.exp (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ)))) :
    ∃ b : Fin 2 → Fin 2 → Bool, goodSigns b = true ∧
      ∀ j : Fin 6,
        QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall
          (fun i => fullCenterCyclePhase b i j) (1 / 36)
          (fun i => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard H i j) :=
  actual_source_columns_in_cycle_ball H s hFlat hColumn hRow hEnergy hE hB hC

/-- Concrete nonzero-displaced Hadamard fixture consumed end-to-end by
`actual_source_columns_in_cycle_ball`. -/
example : ∃ b : Fin 2 → Fin 2 → Bool, goodSigns b = true ∧
    (∀ i j, fullCenter b i j =
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.phase (2 * Real.pi * fullCenterCyclePhase b i j)) ∧
    (∀ j, (fun i => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard (fullCenter b) i j) =
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (fun i => fullCenterCyclePhase b i j)) ∧
    (∀ j : Fin 6,
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall
        (fun i => fullCenterCyclePhase b i j) (1 / 36)
        (fun i => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard
          (MUB6SignedSeedNonzero.H (radianPhase (1 / 64))) i j)) := by
  have hz := phase_normSq (1 / 64)
  obtain ⟨b, hgood, hCols⟩ :=
    actual_source_columns_in_cycle_ball
      (MUB6SignedSeedNonzero.H (radianPhase (1 / 64)))
      (MUB6SignedSeedNonzero.displacement (1 / 64))
      (MUB6SignedSeedNonzero.H_flat _ hz)
      (MUB6SignedSeedNonzero.H_column_gram _ hz)
      (MUB6SignedSeedNonzero.H_row_gram _ hz)
      (by rw [MUB6SignedSeedNonzero.displacement_energy]; norm_num)
      (MUB6SignedSeedNonzero.E_match _)
      (MUB6SignedSeedNonzero.B_match _)
      (MUB6SignedSeedNonzero.C_match _)
  exact ⟨b, hgood, fullCenter_eq_phase b hgood,
    normalizeHadamard_fullCenter_eq_cycleVector b hgood, hCols⟩

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed.completion_block_frobenius_sq
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed.actual_source_grid_free_lower_block_sharp
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed.actual_source_grid_free_full_matrix
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed.cycle_chord_norm_lower
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed.full_matrix_cycles_phase_bound
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed.actual_source_grid_free_full_matrix_with_cycles_phase
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed.fullCenter_canonicalSigns_fourier
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed.fullCenter_eq_submatrix_canonical
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed.fullCenter_fourier_orbit
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed.fullCenter_is_complex_hadamard
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed.zeta6_eq_phase
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed.zeta6_pow_eq_phase
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed.canonicalCenter_eq_phase
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed.fullCenter_eq_phase
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed.normalizeHadamard_fullCenter_eq_cycleVector
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed.normalizeHadamard_eq_perturbed_cycleVector
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed.normalizeHadamard_column_inBall
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed.actual_source_columns_in_cycle_ball

end QuantumAlgorithm.Tests.MUB6SignedSeedFullMatrix
