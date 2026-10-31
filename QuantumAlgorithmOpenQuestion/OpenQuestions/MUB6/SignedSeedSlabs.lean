import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SignedSeedFrames
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb

set_option autoImplicit false
open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed

lemma entry_norm_le_frobenius (A : Matrix (Fin 4) (Fin 4) ℂ)
    (i j : Fin 4) : ‖A i j‖ ≤ QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius A := by
  have hj : Complex.normSq (A i j) ≤ ∑ k, Complex.normSq (A i k) :=
    Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (A i k)) (Finset.mem_univ j)
  have hi : (∑ k, Complex.normSq (A i k)) ≤ ∑ l, ∑ k, Complex.normSq (A l k) :=
    Finset.single_le_sum (fun l _ => Finset.sum_nonneg
      (fun k _ => Complex.normSq_nonneg (A l k))) (Finset.mem_univ i)
  have h := hj.trans hi
  rw [← QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq, ← Complex.sq_norm] at h
  nlinarith [norm_nonneg (A i j), QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg A]

lemma flat_entry_lower (A D : Matrix (Fin 4) (Fin 4) ℂ) (z : ℝ)
    (hFlat : ∀ i j, Complex.normSq (A i j) = 1)
    (hDist : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (A-D) ≤ z) (i j : Fin 4) :
    1-z ≤ ‖D i j‖ := by
  have hn : ‖A i j‖ = 1 := by
    have h := hFlat i j
    rw [← Complex.sq_norm] at h
    nlinarith [norm_nonneg (A i j)]
  have hd := (entry_norm_le_frobenius (A-D) i j).trans hDist
  have h := norm_sub_norm_le (A i j) (D i j)
  rw [hn] at h
  change ‖A i j - D i j‖ ≤ z at hd
  linarith

lemma paired_energy (u : ℂ) :
    Complex.normSq (-1/2 + (Real.sqrt 6 : ℂ)/2*u) +
    Complex.normSq (-1/2 - (Real.sqrt 6 : ℂ)/2*u) =
      1/2 + 3*Complex.normSq u := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  norm_num
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  ring

lemma paired_lower (u : ℂ)
    (hp : (7/8 : ℝ) ≤ ‖(-1/2 : ℂ) + (Real.sqrt 6 : ℂ)/2*u‖)
    (hm : (7/8 : ℝ) ≤ ‖(-1/2 : ℂ) - (Real.sqrt 6 : ℂ)/2*u‖) :
    (11/32 : ℝ) ≤ Complex.normSq u := by
  have h := paired_energy u
  rw [← Complex.sq_norm, ← Complex.sq_norm] at h
  nlinarith

/-- Two opposite entries constrain the same unitary coefficient jointly. -/
theorem flat_near_comparison (A : Matrix (Fin 4) (Fin 4) ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hFlat : ∀ i j, Complex.normSq (A i j) = 1)
    (hDist : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (A-comparison U) ≤ 1/8) :
    (11/32 : ℝ) ≤ Complex.normSq (U 0 0) ∧
    (11/32 : ℝ) ≤ Complex.normSq (U 0 1) := by
  have h (j : Fin 4) : (7/8 : ℝ) ≤ ‖comparison U 0 j‖ := by
    have hj := flat_entry_lower A (comparison U) (1/8) hFlat hDist 0 j
    linarith
  constructor
  · apply paired_lower
    · simpa only [comparison_00] using h 0
    · simpa only [comparison_01] using h 1
  · apply paired_lower
    · simpa only [comparison_02] using h 2
    · simpa only [comparison_03] using h 3

lemma phase_normSq (x : ℝ) : Complex.normSq (radianPhase x) = 1 := by
  rw [← Complex.sq_norm]
  simp [radianPhase, Complex.norm_exp]
lemma unitary_00_normSq (a t b c : ℝ) :
    Complex.normSq (unitaryRadianMatrix a t b c 0 0) = Real.cos t ^ 2 := by
  change Complex.normSq (radianPhase (a+b) * (Real.cos t : ℂ)) = _
  rw [Complex.normSq_mul, phase_normSq, one_mul, Complex.normSq_ofReal, pow_two]
lemma unitary_01_normSq (a t b c : ℝ) :
    Complex.normSq (unitaryRadianMatrix a t b c 0 1) = Real.sin t ^ 2 := by
  change Complex.normSq (radianPhase (a+c) * (Real.sin t : ℂ)) = _
  rw [Complex.normSq_mul, phase_normSq, one_mul, Complex.normSq_ofReal, pow_two]

/-- A whole mixing-angle slab is impossible; the other three angles are free. -/
theorem small_mixing_excluded (A : Matrix (Fin 4) (Fin 4) ℂ)
    (a t b c : ℝ) (ht : |t| ≤ 7/12)
    (hFlat : ∀ i j, Complex.normSq (A i j) = 1) :
    ¬ QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (A-comparison (unitaryRadianMatrix a t b c)) ≤ 1/8 := by
  intro hDist
  have h := (flat_near_comparison A _ hFlat hDist).2
  rw [unitary_01_normSq] at h
  have hs := (Real.abs_sin_le_abs (x := t)).trans ht
  nlinarith [sq_abs (Real.sin t), abs_nonneg (Real.sin t)]

/-- The opposite edge of the mixing interval is excluded by the diagonal pair. -/
theorem large_mixing_excluded (A : Matrix (Fin 4) (Fin 4) ℂ)
    (a t b c : ℝ) (ht : |Real.pi/2-t| ≤ 7/12)
    (hFlat : ∀ i j, Complex.normSq (A i j) = 1) :
    ¬ QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (A-comparison (unitaryRadianMatrix a t b c)) ≤ 1/8 := by
  intro hDist
  have h := (flat_near_comparison A _ hFlat hDist).1
  rw [unitary_00_normSq] at h
  have hs := (Real.abs_sin_le_abs (x := Real.pi/2-t)).trans ht
  rw [Real.sin_pi_div_two_sub] at hs
  nlinarith [sq_abs (Real.cos t), abs_nonneg (Real.cos t)]

end QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed
