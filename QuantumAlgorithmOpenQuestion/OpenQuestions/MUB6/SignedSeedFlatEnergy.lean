import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SignedSeedSlabs
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb

/-! Actual signed-seed flatness energy and its perturbation budget. Local only. -/
set_option autoImplicit false
open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed


/-- Actual squared flatness residual, not a surrogate matrix constraint. -/
noncomputable def flatEnergy (D : Matrix (Fin 4) (Fin 4) ℂ) : ℝ :=
  ∑ i, ∑ j, (Complex.normSq (D i j) - 1)^2

lemma paired_residual_energy (u : ℂ) (e : ℝ) (he : e^2 = 1) :
    2 * (Complex.normSq ((e : ℂ)/2 + (Real.sqrt 6 : ℂ)/2*u)-1)^2 +
    2 * (Complex.normSq ((e : ℂ)/2 - (Real.sqrt 6 : ℂ)/2*u)-1)^2 =
      9*(Complex.normSq u-1/2)^2 + 6*u.re^2 := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.div_re, Complex.div_im, Complex.ofReal_re, Complex.ofReal_im]
  norm_num
  ring_nf
  have h6 : (Real.sqrt 6)^4 = (36 : ℝ) := by
    rw [show (Real.sqrt 6)^4 = ((Real.sqrt 6)^2)^2 by ring,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have he4 : e^4 = 1 := by rw [show e^4 = (e^2)^2 by ring, he]; norm_num
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), h6, he, he4]
  ring

/-- The four correlated two-by-two blocks, in their actual fixed frames. -/
lemma comparison_table (U : Matrix (Fin 2) (Fin 2) ℂ) :
    comparison U =
      let t : ℂ := (Real.sqrt 6 : ℂ)/2
      !![-1/2+t*U 0 0, -1/2-t*U 0 0, -1/2+t*U 0 1, -1/2-t*U 0 1;
         -1/2-t*U 0 0, -1/2+t*U 0 0, -1/2-t*U 0 1, -1/2+t*U 0 1;
         -1/2+t*U 1 0, -1/2-t*U 1 0,  1/2+t*U 1 1,  1/2-t*U 1 1;
         -1/2-t*U 1 0, -1/2+t*U 1 0,  1/2-t*U 1 1,  1/2+t*U 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [comparison, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      Complex.real_smul, Matrix.mul_apply, Matrix.conjTranspose_apply] <;>
    apply Complex.ext <;>
    norm_num [K, G, seedBlockC, seedBlockE, signs, Fin.sum_univ_succ,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;>
    ring_nf <;> rw [r_sq] <;> ring

/-- Flatness is a coercive sum of squares in all four shared coefficients. -/
theorem comparison_energy_identity (U : Matrix (Fin 2) (Fin 2) ℂ) :
    flatEnergy (comparison U) = ∑ i, ∑ j,
      (9*(Complex.normSq (U i j)-1/2)^2 + 6*(U i j).re^2) := by
  have h00 := paired_residual_energy (U 0 0) (-1) (by norm_num)
  have h01 := paired_residual_energy (U 0 1) (-1) (by norm_num)
  have h10 := paired_residual_energy (U 1 0) (-1) (by norm_num)
  have h11 := paired_residual_energy (U 1 1) 1 (by norm_num)
  rw [comparison_table]
  norm_num [flatEnergy, Fin.sum_univ_succ] at h00 h01 h10 h11 ⊢
  linear_combination h00+h01+h10+h11



lemma scalar_defect (a d : ℂ) (z : ℝ)
    (ha : Complex.normSq a=1) (hd : ‖a-d‖≤z) :
    |Complex.normSq d-1| ≤ (2+z)*‖a-d‖ := by
  have hn : ‖a‖=1 := by
    rw [← Complex.sq_norm] at ha
    nlinarith [norm_nonneg a]
  have hl : |‖d‖-1| ≤ ‖a-d‖ := by
    simpa only [hn, norm_sub_rev] using abs_norm_sub_norm_le d a
  have hu : ‖d‖+1 ≤ 2+z := by
    have h := norm_sub_norm_le d a
    rw [hn, norm_sub_rev] at h
    linarith
  rw [← Complex.sq_norm]
  calc
    |‖d‖^2-1| = abs (‖d‖-1)*(‖d‖+1) := by
      rw [show ‖d‖^2-1=(‖d‖-1)*(‖d‖+1) by ring, abs_mul,
        abs_of_nonneg (show 0 ≤ ‖d‖+1 by positivity)]
    _ ≤ ‖a-d‖*(2+z) :=
      mul_le_mul hl hu (by positivity) (norm_nonneg _)
    _ = _ := mul_comm _ _

/-- One Frobenius budget controls the entire actual flatness residual. -/
theorem flatEnergy_bound (A D : Matrix (Fin 4) (Fin 4) ℂ) (z : ℝ)
    (hA : ∀ i j, Complex.normSq (A i j)=1)
    (hD : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (A-D)≤z) :
    flatEnergy D ≤ (2+z)^2*z^2 := by
  have hz : 0 ≤ z := (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg _).trans hD
  have he (i j : Fin 4) :
      (Complex.normSq (D i j)-1)^2 ≤
        (2+z)^2*Complex.normSq ((A-D) i j) := by
    have hd := (entry_norm_le_frobenius (A-D) i j).trans hD
    have h := scalar_defect (A i j) (D i j) z (hA i j) hd
    have hs := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))).mpr h
    simpa only [sq_abs, mul_pow, Complex.sq_norm, Matrix.sub_apply] using hs
  calc
    flatEnergy D ≤ ∑ i, ∑ j, (2+z)^2*Complex.normSq ((A-D) i j) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => he i j
    _ = (2+z)^2*QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (A-D)^2 := by
      rw [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq]
      simp only [Finset.mul_sum]
    _ ≤ (2+z)^2*z^2 := mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg _) hz).mpr hD) (sq_nonneg _)


end QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed
