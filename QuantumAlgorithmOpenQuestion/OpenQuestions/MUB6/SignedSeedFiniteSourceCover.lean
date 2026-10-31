import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SignedSeedFiniteCenters
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SignedSeedSourceCover
open QuantumAlgorithm.Concepts.SketchSpectral.EvenSvtCore
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb

/-! Eight-center coverage of an actual positive-width signed source ball, not four-basis exclusion. -/
set_option autoImplicit false
open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed


lemma comparison_distance (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (comparison U-comparison V) =
      Real.sqrt 6*QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (U-V) := by
  have hid : comparison U-comparison V =
      (Real.sqrt 6 : ℝ) • (K*(U-V)*Kᴴ) := by
    simp only [comparison, Matrix.mul_sub, Matrix.sub_mul, smul_sub]
    abel
  rw [hid, ← Matrix.smul_mul, ← Matrix.mul_smul]
  rw [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_right _ _
    (by rw [Matrix.conjTranspose_conjTranspose]; exact K_gram)]
  rw [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_left _ _ K_gram]
  apply (sq_eq_sq₀ (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg _))).mp
  rw [mul_pow, QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq,
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq]
  simp only [Matrix.smul_apply, Complex.real_smul, Complex.normSq_mul,
    Complex.normSq_ofReal, pow_two, Finset.mul_sum]

/-- Eight fixed comparison centers cover the whole positive-width source ball.
This is a local completion cover, not a four-basis exclusion theorem. -/
theorem actual_source_covered_by_eight_centers
    (H : Matrix (Fin 6) (Fin 6) ℂ) (s : Fin 9 → ℝ)
    (hFlat : ∀ i j, Complex.normSq (H i j)=1)
    (hColumn : Hᴴ*H=(6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hRow : H*Hᴴ=(6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hEnergy : (∑ k, s k^2) ≤ (1/32 : ℝ)^2)
    (hE : completionBlockE H = seedBlockE
      ((-1 : ℂ)*Complex.exp (Complex.I*(s 0 : ℂ))))
    (hB : completionBlockB H = seedBlockB (fun j : Fin 4 => signs j*
      Complex.exp (Complex.I*(s (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC H = seedBlockC (fun i : Fin 4 => signs i*
      Complex.exp (Complex.I*(s (Fin.natAdd 4 i).succ : ℂ)))) :
    ∃ b : Fin 2 → Fin 2 → Bool, goodSigns b = true ∧
      vertex b ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockD H-comparison (vertex b))
        ≤ (8+17*Real.sqrt 6)/64 := by
  obtain ⟨ja,jt,jb,jc,_,_,hd⟩ :=
    actual_source_covered_by_surviving_cells H s hFlat hColumn hRow hEnergy hE hB hC
  let U := unitaryRadianMatrix
    (2*Real.pi*(((ja.val : ℝ)+1/2)/256)) (mixAngle jt)
    (2*Real.pi*(((jb.val : ℝ)+1/2)/256))
    (2*Real.pi*(((jc.val : ℝ)+1/2)/256))
  have hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ := unitary_radian_matrix_mem_unitary _ _ _ _
  have hf : ∀ i j, Complex.normSq (completionBlockD H i j)=1 :=
    fun i j => hFlat (Fin.natAdd 2 i) (Fin.natAdd 2 j)
  obtain ⟨b,hb,hnear⟩ := near_unitary_vertices (completionBlockD H) U (1/8)
    hU hf hd.le (by norm_num)
  refine ⟨b,goodSigns_of_unitary b hb,hb,?_⟩
  have hs := QuantumAlgorithm.Concepts.SketchSpectral.EvenSvtCore.frobenius_add_bound
    (completionBlockD H-comparison U) (comparison U-comparison (vertex b))
  have hi : completionBlockD H-comparison U+(comparison U-comparison (vertex b)) =
      completionBlockD H-comparison (vertex b) := by abel
  rw [hi, comparison_distance] at hs
  have hm := mul_le_mul_of_nonneg_left hnear (Real.sqrt_nonneg 6)
  change QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockD H-comparison U)<1/8 at hd
  nlinarith


end QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed
