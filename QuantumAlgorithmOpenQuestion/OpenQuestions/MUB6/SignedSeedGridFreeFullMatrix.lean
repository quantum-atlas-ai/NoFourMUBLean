import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SignedSeedGridFreeCenters
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open QuantumAlgorithm.Concepts.SketchSpectral.EvenSvtCore
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb

/-! Full 6×6 grid-free signed center matrix, block Frobenius decomposition,
sharpened lower-block and whole-matrix error budgets (< 1/6), and the
chord-to-cycles phase bridge (< 1/36). This is a local source-cover result
around the fixed signed seed, not a global four-basis exclusion theorem. -/

set_option autoImplicit false
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed

open QuantumAlgorithm.OpenQuestions.MUB6

/-- The full 6×6 signed center matrix assembled from `seedBlockE (-1)`,
`seedBlockB signs`, `seedBlockC signs`, and `comparison (vertex b)`. -/
noncomputable def fullCenter (b : Fin 2 → Fin 2 → Bool) : Matrix (Fin 6) (Fin 6) ℂ :=
  fun i j =>
    if hi : i.val < 2 then
      if hj : j.val < 2 then
        seedBlockE (-1) ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else
        seedBlockB signs ⟨i.val, hi⟩ ⟨j.val - 2, by omega⟩
    else
      if hj : j.val < 2 then
        seedBlockC signs ⟨i.val - 2, by omega⟩ ⟨j.val, hj⟩
      else
        comparison (vertex b) ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩

theorem completionBlockE_fullCenter (b : Fin 2 → Fin 2 → Bool) :
    completionBlockE (fullCenter b) = seedBlockE (-1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem completionBlockB_fullCenter (b : Fin 2 → Fin 2 → Bool) :
    completionBlockB (fullCenter b) = seedBlockB signs := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem completionBlockC_fullCenter (b : Fin 2 → Fin 2 → Bool) :
    completionBlockC (fullCenter b) = seedBlockC signs := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem completionBlockD_fullCenter (b : Fin 2 → Fin 2 → Bool) :
    completionBlockD (fullCenter b) = comparison (vertex b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Every entry of `fullCenter b` has unit modulus squared. -/
theorem fullCenter_flat (b : Fin 2 → Fin 2 → Bool) (i j : Fin 6) :
    Complex.normSq (fullCenter b i j) = 1 := by
  fin_cases i <;> fin_cases j
  · norm_num [fullCenter, seedBlockE]
  · norm_num [fullCenter, seedBlockE]
  · norm_num [fullCenter, seedBlockB, signs]
  · norm_num [fullCenter, seedBlockB, signs]
  · norm_num [fullCenter, seedBlockB, signs]
  · norm_num [fullCenter, seedBlockB, signs]
  · norm_num [fullCenter, seedBlockE]
  · norm_num [fullCenter, seedBlockE]
  · norm_num [fullCenter, seedBlockB, signs]
  · norm_num [fullCenter, seedBlockB, signs]
  · norm_num [fullCenter, seedBlockB, signs]
  · norm_num [fullCenter, seedBlockB, signs]
  · norm_num [fullCenter, seedBlockC, signs]
  · norm_num [fullCenter, seedBlockC, signs]
  · simpa [fullCenter] using vertex_comparison_flat b 0 0
  · simpa [fullCenter] using vertex_comparison_flat b 0 1
  · simpa [fullCenter] using vertex_comparison_flat b 0 2
  · simpa [fullCenter] using vertex_comparison_flat b 0 3
  · norm_num [fullCenter, seedBlockC, signs]
  · norm_num [fullCenter, seedBlockC, signs]
  · simpa [fullCenter] using vertex_comparison_flat b 1 0
  · simpa [fullCenter] using vertex_comparison_flat b 1 1
  · simpa [fullCenter] using vertex_comparison_flat b 1 2
  · simpa [fullCenter] using vertex_comparison_flat b 1 3
  · norm_num [fullCenter, seedBlockC, signs]
  · norm_num [fullCenter, seedBlockC, signs]
  · simpa [fullCenter] using vertex_comparison_flat b 2 0
  · simpa [fullCenter] using vertex_comparison_flat b 2 1
  · simpa [fullCenter] using vertex_comparison_flat b 2 2
  · simpa [fullCenter] using vertex_comparison_flat b 2 3
  · norm_num [fullCenter, seedBlockC, signs]
  · norm_num [fullCenter, seedBlockC, signs]
  · simpa [fullCenter] using vertex_comparison_flat b 3 0
  · simpa [fullCenter] using vertex_comparison_flat b 3 1
  · simpa [fullCenter] using vertex_comparison_flat b 3 2
  · simpa [fullCenter] using vertex_comparison_flat b 3 3

theorem fullCenter_flat_of_goodSigns (b : Fin 2 → Fin 2 → Bool)
    (_hb : goodSigns b = true) (i j : Fin 6) :
    Complex.normSq (fullCenter b i j) = 1 :=
  fullCenter_flat b i j

/-- Exact 6×6 block Frobenius square decomposition into the E, B, C, and D blocks. -/
theorem completion_block_frobenius_sq (M : Matrix (Fin 6) (Fin 6) ℂ) :
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius M ^ 2 =
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockE M) ^ 2 +
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockB M) ^ 2 +
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockC M) ^ 2 +
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockD M) ^ 2 := by
  rw [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq,
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq,
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq,
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq,
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq]
  rw [Fin.sum_univ_add (a := 2) (b := 4)]
  simp only [Fin.sum_univ_add (a := 2) (b := 4), Finset.sum_add_distrib,
    completionBlockE, completionBlockB, completionBlockC, completionBlockD,
    Matrix.submatrix_apply]
  ring

private lemma E0_gram :
    (seedBlockE (-1))ᴴ * seedBlockE (-1) =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [seedBlockE, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two]

private lemma E0_norm : ‖seedBlockE (-1)‖ = Real.sqrt 2 := by
  have he : ‖seedBlockE (-1)‖ ^ 2 = (2 : ℝ) := by
    rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self, E0_gram]
    norm_num [norm_smul]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
    Real.sqrt_nonneg 2, norm_nonneg (seedBlockE (-1))]

private theorem small_energy_near_signs
    (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hE : flatEnergy (comparison U) ≤ 1 / 8) :
    ∃ b : Fin 2 → Fin 2 → Bool, goodSigns b = true ∧
      vertex b ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (U - vertex b) ^ 2 ≤
        flatEnergy (comparison U) / 5 := by
  let e : Fin 2 → Fin 2 → ℝ := fun i j =>
    9 * (Complex.normSq (U i j) - 1 / 2) ^ 2 + 6 * (U i j).re ^ 2
  have htotal : (∑ i, ∑ j, e i j) ≤ 1 / 8 := by
    simpa only [e, comparison_energy_identity] using hE
  have heij (i j : Fin 2) : e i j ≤ 1 / 8 := by
    have hj : e i j ≤ ∑ k, e i k :=
      Finset.single_le_sum (fun k _ => by dsimp [e]; positivity)
        (Finset.mem_univ j)
    have hi : (∑ k, e i k) ≤ ∑ l, ∑ k, e l k :=
      Finset.single_le_sum (fun l _ =>
        Finset.sum_nonneg (fun k _ => by dsimp [e]; positivity))
        (Finset.mem_univ i)
    exact (hj.trans hi).trans htotal
  choose b hb using fun i j =>
    sharp_scalar_rounding (U i j) (heij i j)
  have hsum : (∑ i, ∑ j,
      5 * Complex.normSq (U i j - vertexEntry (b i j))) ≤
      ∑ i, ∑ j, e i j := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    exact hb i j
  have hsum5 : 5 * QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (U - vertex b) ^ 2 ≤
      flatEnergy (comparison U) := by
    rw [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq, comparison_energy_identity]
    simpa only [Finset.mul_sum, vertex, e] using hsum
  have hdistSq : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (U - vertex b) ^ 2 ≤
      flatEnergy (comparison U) / 5 := by linarith
  have hdist : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (U - vertex b) < 1 := by
    nlinarith [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg (U - vertex b)]
  have hbunit : vertex b ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    vertex_unitary_of_det_ne_zero b
      (det_ne_zero_of_near_unitary U (vertex b) hU hdist)
  exact ⟨b, goodSigns_of_unitary b hbunit, hbunit, hdistSq⟩

/-- Preserving the orthogonal span/kernel decomposition at `U = vertex b`
sharpens the lower-block squared Frobenius bound to `< 637569 / 26214400 < (161/1024)^2`. -/
theorem actual_source_grid_free_lower_block_sharp
    (H : Matrix (Fin 6) (Fin 6) ℂ) (s : Fin 9 → ℝ)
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
        (completionBlockD H - comparison (vertex b)) < 161 / 1024 := by
  let E0 := seedBlockE (-1)
  let B0 := seedBlockB signs
  let C0 := seedBlockC signs
  let Astar : ℝ := min 2 (‖E0‖ + 1 / 32)
  let q : ℝ := (1 / 32) ^ 2 * (1 + (Astar ^ 2 + 6) / 4)
  let p : ℝ := q / (Real.sqrt 6 + Real.sqrt (6 - q))
  let Y := Kᴴ * completionBlockD H * K
  have hA0 : 0 ≤ Astar := le_min (by norm_num) (by positivity)
  have hA2 : Astar ≤ 2 := min_le_left _ _
  have hAsq : Astar ^ 2 ≤ 4 := by nlinarith
  have hq : q < 6 := by
    dsimp [q]
    nlinarith [sq_nonneg Astar]
  have hroot2 : Real.sqrt 2 ≤ 17 / 12 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
      Real.sqrt_nonneg 2]
  have hroot6 : Real.sqrt 6 ≤ 49 / 20 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num),
      Real.sqrt_nonneg 6]
  have hA : Astar ≤ 29 / 20 := by
    have h := min_le_right (2 : ℝ) (‖E0‖ + 1 / 32)
    dsimp [Astar]
    rw [E0_norm] at h ⊢
    linarith
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hqBound : q ≤ 7 / 2048 := by
    dsimp [q]
    nlinarith [hAsq]
  have hq6 : 0 ≤ 6 - q := by linarith
  have hrootOther : 2 ≤ Real.sqrt (6 - q) := by
    nlinarith [Real.sq_sqrt hq6, Real.sqrt_nonneg (6 - q)]
  have hroot6lo : 2 ≤ Real.sqrt 6 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num),
      Real.sqrt_nonneg 6]
  have hden : 4 ≤ Real.sqrt 6 + Real.sqrt (6 - q) := by linarith
  have hdenPos : 0 < Real.sqrt 6 + Real.sqrt (6 - q) := by linarith
  have hpBound : p ≤ 1 / 1024 := by
    dsimp [p]
    apply (div_le_iff₀ hdenPos).mpr
    linarith
  have hxs0 : 0 ≤ (Real.sqrt 6 + Astar) / 64 := by positivity
  have hxs : (Real.sqrt 6 + Astar) / 64 ≤ 39 / 640 := by linarith
  have hE0le : ‖E0‖ ≤ Astar := by
    dsimp [E0, Astar]
    apply le_min
    · rw [E0_norm]
      linarith
    · linarith
  have hProjection : G * C0ᴴ = (1 : Matrix (Fin 4) (Fin 4) ℂ) - K * Kᴴ := by
    dsimp [C0]
    rw [C_star]
    exact range_projection
  have hDef := completion_phase_deficit_trace_bound H (-1) signs signs s
    (1 / 32) 2 K K G (by norm_num) signs_unit signs_unit (by norm_num)
    hEnergy (by norm_num) hColumn hRow K_gram K_gram B_kernel
    hProjection (by rw [G_norm])
  have hDeficit :
      ((6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Yᴴ * Y).PosSemidef ∧
        ((6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Yᴴ * Y).trace.re ≤ q := by
    simpa only [Y, Astar, q, E0, C0, show (2 : ℝ) ^ 2 = 4 by norm_num]
      using hDef hE hB hC
  obtain ⟨V, hV, hPolar⟩ :=
    polar_deficit_comparator Y (a := 6) (q := q) (by norm_num)
      hDeficit.1 hDeficit.2 hq
  have hPolarBound : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Y - Real.sqrt 6 • V) ≤ p := by
    simpa only [p] using hPolar
  have hp : 0 ≤ p :=
    (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg (Y - Real.sqrt 6 • V)).trans hPolarBound
  have hActualE : ‖completionBlockE H‖ ≤ Astar := by
    rw [hE]
    simpa only [Astar, E0] using
      (seed_phase_operator_bound (-1 : ℂ) s (1 / 32) (by norm_num)
        (by norm_num) hEnergy)
  have hSeedError :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockE H - E0) ^ 2 +
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockB H - B0) ^ 2 +
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockC H - C0) ^ 2 ≤
        (1 / 32 : ℝ) ^ 2 := by
    rw [hE, hB, hC]
    exact (seed_block_displacement_sq_bound (-1) signs signs s
      (by norm_num) signs_unit signs_unit).trans hEnergy
  have h64 : ((Real.sqrt 6 + Astar) / 2) ^ 2 * (1 / 32 : ℝ) ^ 2 =
      ((Real.sqrt 6 + Astar) / 64) ^ 2 := by ring
  have hxsSq : ((Real.sqrt 6 + Astar) / 64) ^ 2 ≤ (39 / 640 : ℝ) ^ 2 :=
    (sq_le_sq₀ hxs0 (by norm_num)).mpr hxs
  have hPiecesV := completion_comparison_piece_identities H E0 B0 C0
    K K G G V hColumn hRow K_gram K_gram B_kernel B_inverse
    range_projection hProjection
  have hTwoV := completion_two_span_square_bound H E0 B0 C0
    K K G G V 2 Astar hColumn hRow K_gram K_gram B_kernel
    B_inverse range_projection hProjection (by norm_num) hA0
    hE0le hActualE (by rw [G_norm]) (by rw [G_norm])
  have hSpanV :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        ((completionBlockD H - comparison V) * (1 - K * Kᴴ)) ^ 2 +
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        ((1 - K * Kᴴ) * (completionBlockD H - comparison V) * (K * Kᴴ)) ^ 2 ≤
        ((Real.sqrt 6 + Astar) / 64) ^ 2 := by
    have hh := hTwoV
    dsimp only [E0, B0, C0] at hh
    simp only [comparison] at hh ⊢
    have hs := mul_le_mul_of_nonneg_left hSeedError
      (sq_nonneg ((Real.sqrt 6 + Astar) / 2))
    exact (hh.trans hs).trans_eq h64
  have hKNormV :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (K * (Y - Real.sqrt 6 • V) * Kᴴ) =
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Y - Real.sqrt 6 • V) := by
    rw [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_right _ _
      (by rw [Matrix.conjTranspose_conjTranspose]; exact K_gram),
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_left _ _ K_gram]
  have hTotalV :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockD H - comparison V) ^ 2 ≤
      ((Real.sqrt 6 + Astar) / 64) ^ 2 + p ^ 2 := by
    have hPyth := hPiecesV.2.2.2.2
    have hK := hPiecesV.2.2.1
    have hKsq : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (K * (Y - Real.sqrt 6 • V) * Kᴴ) ^ 2 ≤ p ^ 2 := by
      rw [hKNormV]
      exact (sq_le_sq₀ (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg _) hp).mpr hPolarBound
    simp only [hK] at hPyth
    simp only [comparison, E0, C0, Y] at hSpanV hPyth hKsq ⊢
    linarith [hSpanV, hKsq]
  have hDistV : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockD H - comparison V) ≤ 1 / 16 := by
    have hsq : ((Real.sqrt 6 + Astar) / 64) ^ 2 + p ^ 2 ≤
        (39 / 640 : ℝ) ^ 2 + (1 / 1024 : ℝ) ^ 2 :=
      add_le_add hxsSq ((sq_le_sq₀ hp (by norm_num)).mpr hpBound)
    have hstrict : (39 / 640 : ℝ) ^ 2 + (1 / 1024 : ℝ) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by norm_num
    exact (sq_le_sq₀ (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg _) (by norm_num)).mp
      ((hTotalV.trans hsq).trans hstrict)
  have hFlatD : ∀ i j, Complex.normSq (completionBlockD H i j) = 1 :=
    fun i j => hFlat (Fin.natAdd 2 i) (Fin.natAdd 2 j)
  have hEbound : flatEnergy (comparison V) ≤
      (33 / 16 : ℝ) ^ 2 * (1 / 16 : ℝ) ^ 2 := by
    simpa only [show (2 + (1 / 16 : ℝ)) = 33 / 16 by norm_num] using
      flatEnergy_bound (completionBlockD H) (comparison V) (1 / 16)
        hFlatD hDistV
  have hSmall : flatEnergy (comparison V) ≤ 1 / 8 :=
    hEbound.trans (by norm_num)
  obtain ⟨b, hgood, hunit, hcloseSq⟩ :=
    small_energy_near_signs V hV hSmall
  have hPiecesB := completion_comparison_piece_identities H E0 B0 C0
    K K G G (vertex b) hColumn hRow K_gram K_gram B_kernel B_inverse
    range_projection hProjection
  have hTwoB := completion_two_span_square_bound H E0 B0 C0
    K K G G (vertex b) 2 Astar hColumn hRow K_gram K_gram B_kernel
    B_inverse range_projection hProjection (by norm_num) hA0
    hE0le hActualE (by rw [G_norm]) (by rw [G_norm])
  have hSpanB :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        ((completionBlockD H - comparison (vertex b)) * (1 - K * Kᴴ)) ^ 2 +
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        ((1 - K * Kᴴ) * (completionBlockD H - comparison (vertex b)) * (K * Kᴴ)) ^ 2 ≤
        (39 / 640 : ℝ) ^ 2 := by
    have hh := hTwoB
    dsimp only [E0, B0, C0] at hh
    simp only [comparison] at hh ⊢
    have hs := mul_le_mul_of_nonneg_left hSeedError
      (sq_nonneg ((Real.sqrt 6 + Astar) / 2))
    exact ((hh.trans hs).trans_eq h64).trans hxsSq
  have hKNormB :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (K * (Y - Real.sqrt 6 • vertex b) * Kᴴ) =
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Y - Real.sqrt 6 • vertex b) := by
    rw [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_right _ _
      (by rw [Matrix.conjTranspose_conjTranspose]; exact K_gram),
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_left _ _ K_gram]
  have hScaleSq :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius ((Real.sqrt 6 : ℝ) • (V - vertex b)) ^ 2 =
        6 * QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (V - vertex b) ^ 2 := by
    rw [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq, QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq]
    simp only [Matrix.smul_apply, Complex.real_smul, Complex.normSq_mul,
      Complex.normSq_ofReal, ← Finset.mul_sum]
    rw [← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  have hScaleLt :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius ((Real.sqrt 6 : ℝ) • (V - vertex b)) <
        73 / 512 := by
    have hnum : 6 * ((33 / 16 : ℝ) ^ 2 * (1 / 16 : ℝ) ^ 2 / 5) < (73 / 512 : ℝ) ^ 2 := by
      norm_num
    have h6bound : 6 * QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (V - vertex b) ^ 2 <
        (73 / 512 : ℝ) ^ 2 := by
      linarith [hcloseSq, hEbound, hnum]
    rw [← hScaleSq] at h6bound
    exact (sq_lt_sq₀ (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg _) (by norm_num)).mp h6bound
  have hResidualEq :
      Y - (Real.sqrt 6 : ℝ) • vertex b =
        (Y - (Real.sqrt 6 : ℝ) • V) + (Real.sqrt 6 : ℝ) • (V - vertex b) := by
    rw [smul_sub]
    abel
  have hResidualLt :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Y - (Real.sqrt 6 : ℝ) • vertex b) <
        147 / 1024 := by
    have htri :
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Y - (Real.sqrt 6 : ℝ) • vertex b) ≤
          QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Y - (Real.sqrt 6 : ℝ) • V) +
            QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius ((Real.sqrt 6 : ℝ) • (V - vertex b)) := by
      rw [hResidualEq]
      exact QuantumAlgorithm.Concepts.SketchSpectral.EvenSvtCore.frobenius_add_bound _ _
    linarith [htri, hPolarBound, hpBound, hScaleLt]
  have hKernelSq :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (K * (Y - Real.sqrt 6 • vertex b) * Kᴴ) ^ 2 < (147 / 1024 : ℝ) ^ 2 := by
    rw [hKNormB]
    exact (sq_lt_sq₀ (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg _) (by norm_num)).mpr hResidualLt
  have hTotalB :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockD H - comparison (vertex b)) ^ 2 <
        637569 / 26214400 := by
    have hPyth := hPiecesB.2.2.2.2
    have hK := hPiecesB.2.2.1
    simp only [hK] at hPyth
    simp only [comparison, E0, C0, Y] at hSpanB hPyth hKernelSq ⊢
    have hnum : (39 / 640 : ℝ) ^ 2 + (147 / 1024 : ℝ) ^ 2 = 637569 / 26214400 := by
      norm_num
    linarith [hPyth, hSpanB, hKernelSq, hnum]
  have hTotalB161Sq :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockD H - comparison (vertex b)) ^ 2 <
        (161 / 1024 : ℝ) ^ 2 := by
    linarith [hTotalB, show (637569 / 26214400 : ℝ) < (161 / 1024 : ℝ) ^ 2 by norm_num]
  have hTotalB161 :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockD H - comparison (vertex b)) <
        161 / 1024 :=
    (sq_lt_sq₀ (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg _) (by norm_num)).mp hTotalB161Sq
  exact ⟨b, hgood, hunit, hSeedError, hTotalB, hTotalB161Sq, hTotalB161⟩

/-- Full 6×6 grid-free Hadamard distance bound: every actual source in the closed
nine-phase ball of radius 1/32 lies within strict Frobenius distance `< 1/6`
(and squared distance `< 663169 / 26214400`) of one of the eight full signed centers. -/
theorem actual_source_grid_free_full_matrix
    (H : Matrix (Fin 6) (Fin 6) ℂ) (s : Fin 9 → ℝ)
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
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (H - fullCenter b) < 1 / 6 := by
  obtain ⟨b, hgood, hunit, hSeedSq, hDSq, _, _⟩ :=
    actual_source_grid_free_lower_block_sharp H s hFlat hColumn hRow hEnergy hE hB hC
  have hSubE : completionBlockE (H - fullCenter b) =
      completionBlockE H - seedBlockE (-1) := by
    rw [← completionBlockE_fullCenter b]
    rfl
  have hSubB : completionBlockB (H - fullCenter b) =
      completionBlockB H - seedBlockB signs := by
    rw [← completionBlockB_fullCenter b]
    rfl
  have hSubC : completionBlockC (H - fullCenter b) =
      completionBlockC H - seedBlockC signs := by
    rw [← completionBlockC_fullCenter b]
    rfl
  have hSubD : completionBlockD (H - fullCenter b) =
      completionBlockD H - comparison (vertex b) := by
    rw [← completionBlockD_fullCenter b]
    rfl
  have hFullSq : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (H - fullCenter b) ^ 2 <
      663169 / 26214400 := by
    rw [completion_block_frobenius_sq (H - fullCenter b),
      hSubE, hSubB, hSubC, hSubD]
    have hnum : (1 / 32 : ℝ) ^ 2 + 637569 / 26214400 = 663169 / 26214400 := by
      norm_num
    linarith [hSeedSq, hDSq, hnum]
  have hFull : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (H - fullCenter b) < 1 / 6 := by
    have hlt : (663169 / 26214400 : ℝ) < (1 / 6 : ℝ) ^ 2 := by norm_num
    exact (sq_lt_sq₀ (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg _) (by norm_num)).mp
      (hFullSq.trans hlt)
  exact ⟨b, hgood, hunit, hDSq, hFullSq, hFull⟩

private lemma three_mul_le_sin_pi_mul (φ : ℝ) (h0 : 0 ≤ φ) (h1 : φ ≤ 1 / 6) :
    3 * φ ≤ Real.sin (Real.pi * φ) := by
  have h2 : ∀ (x : ℝ), x ∈ Set.Icc 0 Real.pi → ∀ (y : ℝ), y ∈ Set.Icc 0 Real.pi →
      ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • Real.sin x + b • Real.sin y ≤ Real.sin (a • x + b • y) :=
    strictConcaveOn_sin_Icc.concaveOn.2
  have hconc := h2 0 ⟨le_rfl, Real.pi_pos.le⟩
    (Real.pi / 6) ⟨by positivity, by linarith [Real.pi_pos]⟩
    (1 - 6 * φ) (6 * φ) (by linarith) (by linarith) (by ring)
  simp only [Real.sin_zero, Real.sin_pi_div_six, smul_eq_mul] at hconc
  have harg : (1 - 6 * φ) * 0 + 6 * φ * (Real.pi / 6) = Real.pi * φ := by ring
  rw [harg] at hconc
  linarith

private lemma three_mul_abs_le_abs_sin_pi_mul (φ : ℝ) (hφ : |φ| ≤ 1 / 6) :
    3 * |φ| ≤ |Real.sin (Real.pi * φ)| := by
  rcases le_total 0 φ with h0 | h0
  · rw [abs_of_nonneg h0] at hφ ⊢
    exact (three_mul_le_sin_pi_mul φ h0 hφ).trans (le_abs_self _)
  · have hneg0 : 0 ≤ -φ := neg_nonneg.mpr h0
    have hneg1 : -φ ≤ 1 / 6 := by
      rwa [abs_of_nonpos h0] at hφ
    have h := three_mul_le_sin_pi_mul (-φ) hneg0 hneg1
    have hsin : Real.sin (Real.pi * (-φ)) = -Real.sin (Real.pi * φ) := by
      rw [mul_neg, Real.sin_neg]
    rw [hsin] at h
    rw [abs_of_nonpos h0]
    exact h.trans (neg_le_abs _)

/-- Sharp chord lower bound on `[-1/6, 1/6]` in cycles (`|θ| ≤ π/3` in radians):
`6 * |φ| ≤ ‖exp(2πi φ) - 1‖`. -/
theorem cycle_chord_norm_lower (φ : ℝ) (hφ : |φ| ≤ 1 / 6) :
    6 * |φ| ≤ ‖Complex.exp (2 * Real.pi * Complex.I * (φ : ℂ)) - 1‖ := by
  have hexp : 2 * Real.pi * Complex.I * (φ : ℂ) =
      Complex.I * ((2 * Real.pi * φ : ℝ) : ℂ) := by
    push_cast
    ring
  have hnorm : ‖Complex.exp (2 * Real.pi * Complex.I * (φ : ℂ)) - 1‖ =
      2 * |Real.sin (Real.pi * φ)| := by
    rw [hexp, Complex.norm_exp_I_mul_ofReal_sub_one]
    have hdiv : 2 * Real.pi * φ / 2 = Real.pi * φ := by ring
    simp [hdiv]
  rw [hnorm]
  linarith [three_mul_abs_le_abs_sin_pi_mul φ hφ]

/-- Squared chord lower bound for any unit-modulus complex center entry. -/
theorem cycle_chord_normSq_lower (c h : ℂ) (φ : ℝ)
    (hc : Complex.normSq c = 1) (hφ : |φ| ≤ 1 / 6)
    (hh : h = c * Complex.exp (2 * Real.pi * Complex.I * (φ : ℂ))) :
    36 * φ ^ 2 ≤ Complex.normSq (h - c) := by
  rw [hh, show c * Complex.exp (2 * Real.pi * Complex.I * (φ : ℂ)) - c =
    c * (Complex.exp (2 * Real.pi * Complex.I * (φ : ℂ)) - 1) by ring]
  rw [Complex.normSq_mul, hc, one_mul, Complex.normSq_eq_norm_sq]
  have hlow := cycle_chord_norm_lower φ hφ
  have hsq := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr hlow
  nlinarith [sq_abs φ]

/-- Matrix-wide squared cycles-phase energy bound from entrywise chord lower bounds. -/
theorem full_matrix_cycles_phase_sq_le
    (H : Matrix (Fin 6) (Fin 6) ℂ) (b : Fin 2 → Fin 2 → Bool)
    (φ : Fin 6 → Fin 6 → ℝ)
    (hφ : ∀ i j, |φ i j| ≤ 1 / 6)
    (hPhase : ∀ i j, H i j = fullCenter b i j *
      Complex.exp (2 * Real.pi * Complex.I * (φ i j : ℂ))) :
    36 * (∑ i, ∑ j, (φ i j) ^ 2) ≤
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (H - fullCenter b) ^ 2 := by
  rw [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  exact cycle_chord_normSq_lower (fullCenter b i j) (H i j) (φ i j)
    (fullCenter_flat b i j) (hφ i j) (hPhase i j)

/-- Chord-to-cycles phase bound: any cycles-phase matrix `φ` with `|φ i j| ≤ 1/6`
representing `H` around `fullCenter b` within Frobenius distance `< 1/6` has
`ℓ₂` phase norm `< 1/36 < 3/100 = 0.03`. -/
theorem full_matrix_cycles_phase_bound
    (H : Matrix (Fin 6) (Fin 6) ℂ) (b : Fin 2 → Fin 2 → Bool)
    (φ : Fin 6 → Fin 6 → ℝ)
    (hφ : ∀ i j, |φ i j| ≤ 1 / 6)
    (hPhase : ∀ i j, H i j = fullCenter b i j *
      Complex.exp (2 * Real.pi * Complex.I * (φ i j : ℂ)))
    (hDist : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (H - fullCenter b) < 1 / 6) :
    (∑ i, ∑ j, (φ i j) ^ 2) < (1 / 36 : ℝ) ^ 2 ∧
      Real.sqrt (∑ i, ∑ j, (φ i j) ^ 2) < 1 / 36 ∧
      Real.sqrt (∑ i, ∑ j, (φ i j) ^ 2) < 3 / 100 := by
  have h36 := full_matrix_cycles_phase_sq_le H b φ hφ hPhase
  have hNonneg := QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg (H - fullCenter b)
  have hDistSq : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (H - fullCenter b) ^ 2 <
      (1 / 6 : ℝ) ^ 2 := by
    nlinarith [hDist, hNonneg]
  have hSumSq : (∑ i, ∑ j, (φ i j) ^ 2) < (1 / 36 : ℝ) ^ 2 := by
    linarith [h36, hDistSq]
  have hSumNonneg : 0 ≤ ∑ i, ∑ j, (φ i j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (φ i j)
  have hSqrt : Real.sqrt (∑ i, ∑ j, (φ i j) ^ 2) < 1 / 36 := by
    nlinarith [Real.sq_sqrt hSumNonneg,
      Real.sqrt_nonneg (∑ i, ∑ j, (φ i j) ^ 2), hSumSq]
  exact ⟨hSumSq, hSqrt, by linarith⟩

/-- Principal-value relative phase in cycles between a center entry `c` and `h`. -/
noncomputable def principalCyclePhase (c h : ℂ) : ℝ :=
  ((starRingEnd ℂ) c * h).arg / (2 * Real.pi)

private lemma entry_norm_le_frobenius_six (A : Matrix (Fin 6) (Fin 6) ℂ)
    (i j : Fin 6) : ‖A i j‖ ≤ QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius A := by
  have hj : Complex.normSq (A i j) ≤ ∑ k, Complex.normSq (A i k) :=
    Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (A i k)) (Finset.mem_univ j)
  have hi : (∑ k, Complex.normSq (A i k)) ≤ ∑ l, ∑ k, Complex.normSq (A l k) :=
    Finset.single_le_sum (fun l _ => Finset.sum_nonneg
      (fun k _ => Complex.normSq_nonneg (A l k))) (Finset.mem_univ i)
  have h := hj.trans hi
  rw [← QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq, ← Complex.sq_norm] at h
  nlinarith [norm_nonneg (A i j), QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg A]

private lemma principalCyclePhase_spec (c h : ℂ)
    (hc : Complex.normSq c = 1) (hh : Complex.normSq h = 1)
    (hdist : ‖h - c‖ ≤ 2 / 3) :
    |principalCyclePhase c h| ≤ 1 / 6 ∧
      h = c * Complex.exp (2 * Real.pi * Complex.I * (principalCyclePhase c h : ℂ)) := by
  let w : ℂ := (starRingEnd ℂ) c * h
  have hw_normSq : Complex.normSq w = 1 := by
    dsimp [w]
    rw [Complex.normSq_mul, Complex.normSq_conj, hc, hh, one_mul]
  have hw_norm : ‖w‖ = 1 := by
    rw [Complex.normSq_eq_norm_sq] at hw_normSq
    nlinarith [norm_nonneg w]
  have hc_norm : ‖c‖ = 1 := by
    have hcn := hc
    rw [Complex.normSq_eq_norm_sq] at hcn
    nlinarith [norm_nonneg c]
  have hcc' : (starRingEnd ℂ) c * c = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, hc]
    norm_num
  have hcc : c * (starRingEnd ℂ) c = 1 := by
    rw [mul_comm, hcc']
  have hexp_w : Complex.exp (Complex.I * (w.arg : ℂ)) = w := by
    have h := Complex.norm_mul_exp_arg_mul_I w
    rw [hw_norm, Complex.ofReal_one, one_mul, mul_comm _ Complex.I] at h
    exact h
  have h_eq : h = c * Complex.exp (2 * Real.pi * Complex.I * (principalCyclePhase c h : ℂ)) := by
    have h_arg : 2 * Real.pi * Complex.I * (principalCyclePhase c h : ℂ) =
        Complex.I * (w.arg : ℂ) := by
      dsimp [principalCyclePhase, w]
      have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
      push_cast
      field_simp [hpi]
    rw [h_arg, hexp_w]
    dsimp [w]
    rw [← mul_assoc, hcc, one_mul]
  have hw_sub : w - 1 = (starRingEnd ℂ) c * (h - c) := by
    dsimp [w]
    rw [mul_sub, hcc']
  have hw_dist : ‖w - 1‖ = ‖h - c‖ := by
    rw [hw_sub, norm_mul, Complex.norm_conj, hc_norm, one_mul]
  have harg_le : |w.arg / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [Complex.abs_arg_le_pi w]
  have hjordan := Real.mul_abs_le_abs_sin harg_le
  have hchord : ‖w - 1‖ = 2 * |Real.sin (w.arg / 2)| := by
    calc
      ‖w - 1‖ = ‖Complex.exp (Complex.I * (w.arg : ℂ)) - 1‖ := by rw [hexp_w]
      _ = ‖2 * Real.sin (w.arg / 2)‖ := Complex.norm_exp_I_mul_ofReal_sub_one w.arg
      _ = 2 * |Real.sin (w.arg / 2)| := by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 : 2 * (2 / Real.pi * |w.arg / 2|) ≤ 2 / 3 := by
    linarith [hjordan, hchord, hw_dist, hdist]
  have h2 : 2 * (2 / Real.pi * |w.arg / 2|) = 4 * |principalCyclePhase c h| := by
    dsimp [principalCyclePhase, w]
    rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos Real.two_pi_pos]
    ring
  exact ⟨by linarith, h_eq⟩

/-- End-to-end grid-free full-matrix and principal cycles-phase theorem:
every actual source in the closed nine-phase ball of radius 1/32 admits a joint
witness `(b, φ)` with `‖H - fullCenter b‖_F < 1/6` and `‖φ‖₂ < 1/36 < 3/100`. -/
theorem actual_source_grid_free_full_matrix_with_cycles_phase
    (H : Matrix (Fin 6) (Fin 6) ℂ) (s : Fin 9 → ℝ)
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
    ∃ b : Fin 2 → Fin 2 → Bool, ∃ φ : Fin 6 → Fin 6 → ℝ,
      goodSigns b = true ∧
      vertex b ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (completionBlockD H - comparison (vertex b)) ^ 2 < 637569 / 26214400 ∧
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (H - fullCenter b) ^ 2 < 663169 / 26214400 ∧
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (H - fullCenter b) < 1 / 6 ∧
      (∀ i j, |φ i j| ≤ 1 / 6) ∧
      (∀ i j, H i j = fullCenter b i j *
        Complex.exp (2 * Real.pi * Complex.I * (φ i j : ℂ))) ∧
      (∑ i, ∑ j, (φ i j) ^ 2) < (1 / 36 : ℝ) ^ 2 ∧
      Real.sqrt (∑ i, ∑ j, (φ i j) ^ 2) < 1 / 36 ∧
      Real.sqrt (∑ i, ∑ j, (φ i j) ^ 2) < 3 / 100 := by
  obtain ⟨b, hgood, hunit, hDSq, hFullSq, hFull⟩ :=
    actual_source_grid_free_full_matrix H s hFlat hColumn hRow hEnergy hE hB hC
  let φ : Fin 6 → Fin 6 → ℝ := fun i j => principalCyclePhase (fullCenter b i j) (H i j)
  have hEntrySpec (i j : Fin 6) :
      |φ i j| ≤ 1 / 6 ∧
        H i j = fullCenter b i j *
          Complex.exp (2 * Real.pi * Complex.I * (φ i j : ℂ)) := by
    have hij : ‖H i j - fullCenter b i j‖ ≤ 2 / 3 := by
      have h1 := (entry_norm_le_frobenius_six (H - fullCenter b) i j).trans hFull.le
      change ‖H i j - fullCenter b i j‖ ≤ 1 / 6 at h1
      linarith
    exact principalCyclePhase_spec (fullCenter b i j) (H i j)
      (fullCenter_flat b i j) (hFlat i j) hij
  have hφ (i j : Fin 6) : |φ i j| ≤ 1 / 6 := (hEntrySpec i j).1
  have hPhase (i j : Fin 6) :
      H i j = fullCenter b i j *
        Complex.exp (2 * Real.pi * Complex.I * (φ i j : ℂ)) := (hEntrySpec i j).2
  obtain ⟨hSumSq, hSqrt36, hSqrt100⟩ :=
    full_matrix_cycles_phase_bound H b φ hφ hPhase hFull
  exact ⟨b, φ, hgood, hunit, hDSq, hFullSq, hFull, hφ, hPhase,
    hSumSq, hSqrt36, hSqrt100⟩

end QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed
