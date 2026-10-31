import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SignedSeedFiniteSourceCover
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.CompletionComparisonPieces
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb

set_option autoImplicit false
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
namespace QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed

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

/-- Direct polar comparison uses the actual compressed unitary, before
sampling a four-angle grid.  It is a completion bound, not exclusion. -/
theorem grid_free_polar_square
    (H : Matrix (Fin 6) (Fin 6) ℂ) (s : Fin 9 → ℝ)
    (hColumn : Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hRow : H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hEnergy : (∑ k, s k ^ 2) ≤ (1/32 : ℝ)^2)
    (hE : completionBlockE H = seedBlockE
      ((-1 : ℂ)*Complex.exp (Complex.I*(s 0 : ℂ))))
    (hB : completionBlockB H = seedBlockB (fun j : Fin 4 => signs j*
      Complex.exp (Complex.I*(s (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC H = seedBlockC (fun i : Fin 4 => signs i*
      Complex.exp (Complex.I*(s (Fin.natAdd 4 i).succ : ℂ)))) :
    ∃ V : Matrix (Fin 2) (Fin 2) ℂ,
      V ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      let Astar := min (2 : ℝ) (‖seedBlockE (-1)‖+1/32)
      let q := (1/32 : ℝ)^2*(1+(Astar^2+6)/4)
      let p := q/(Real.sqrt 6+Real.sqrt (6-q))
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockD H-comparison V)^2 ≤
        (((Real.sqrt 6+Astar)/64)^2+p^2) := by
  let E0 := seedBlockE (-1)
  let B0 := seedBlockB signs
  let C0 := seedBlockC signs
  let Astar : ℝ := min 2 (‖E0‖+1/32)
  let q : ℝ := (1/32)^2*(1+(Astar^2+6)/4)
  let p : ℝ := q/(Real.sqrt 6+Real.sqrt (6-q))
  let Y := Kᴴ * completionBlockD H * K
  have hA0 : 0 ≤ Astar := le_min (by norm_num) (by positivity)
  have hA2 : Astar ≤ 2 := min_le_left _ _
  have hq : q < 6 := by
    dsimp [q]
    nlinarith [sq_nonneg Astar]
  have hProjection : G * C0ᴴ = (1 : Matrix (Fin 4) (Fin 4) ℂ)-K*Kᴴ := by
    dsimp [C0]
    rw [C_star]
    exact range_projection
  have hDef := completion_phase_deficit_trace_bound H (-1) signs signs s
    (1/32) 2 K K G (by norm_num) signs_unit signs_unit (by norm_num)
    hEnergy (by norm_num) hColumn hRow K_gram K_gram B_kernel
    hProjection (by rw [G_norm])
  have hDeficit :
      ((6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Yᴴ*Y).PosSemidef ∧
        ((6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Yᴴ*Y).trace.re ≤ q := by
    simpa only [Y, Astar, q, E0, C0, show (2 : ℝ)^2 = 4 by norm_num]
      using hDef hE hB hC
  obtain ⟨V, hV, hPolar⟩ :=
    polar_deficit_comparator Y (a := 6) (q := q) (by norm_num)
      hDeficit.1 hDeficit.2 hq
  have hp : 0 ≤ p :=
    (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg
      (Y - Real.sqrt 6 • V)).trans (by simpa only [p] using hPolar)
  have hE0le : ‖E0‖ ≤ Astar := by
    dsimp [E0,Astar]
    apply le_min
    · rw [E0_norm]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
        Real.sqrt_nonneg 2]
    · linarith
  have hActualE : ‖completionBlockE H‖ ≤ Astar := by
    rw [hE]
    simpa only [Astar,E0] using
      (seed_phase_operator_bound (-1 : ℂ) s (1/32) (by norm_num)
        (by norm_num) hEnergy)
  have hPieces := completion_comparison_piece_identities H E0 B0 C0
    K K G G V hColumn hRow K_gram K_gram B_kernel B_inverse
    range_projection hProjection
  have hTwo := completion_two_span_square_bound H E0 B0 C0
    K K G G V 2 Astar hColumn hRow K_gram K_gram B_kernel
    B_inverse range_projection hProjection (by norm_num) hA0
    hE0le hActualE (by rw [G_norm])
    (by rw [G_norm])
  have hSeedError :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockE H-E0)^2 +
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockB H-B0)^2 +
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockC H-C0)^2 ≤
        (1/32 : ℝ)^2 := by
    rw [hE,hB,hC]
    exact (seed_block_displacement_sq_bound (-1) signs signs s
      (by norm_num) signs_unit signs_unit).trans hEnergy
  have hSpan :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        ((completionBlockD H-comparison V)*(1-K*Kᴴ))^2 +
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        ((1-K*Kᴴ)*(completionBlockD H-comparison V)*(K*Kᴴ))^2 ≤
        ((Real.sqrt 6+Astar)/64)^2 := by
    have hh := hTwo
    dsimp only [E0,B0,C0] at hh
    simp only [comparison] at hh ⊢
    have hs := mul_le_mul_of_nonneg_left hSeedError
      (sq_nonneg ((Real.sqrt 6+Astar)/2))
    nlinarith [hh,hs]
  have hKNorm :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (K * (Y-Real.sqrt 6 • V) * Kᴴ) =
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Y-Real.sqrt 6 • V) := by
    rw [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_right _ _
      (by rw [Matrix.conjTranspose_conjTranspose]; exact K_gram),
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_left _ _ K_gram]
  have hTotal :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockD H-comparison V)^2 ≤
      ((Real.sqrt 6+Astar)/64)^2+p^2 := by
    have hPyth := hPieces.2.2.2.2
    have hK := hPieces.2.2.1
    have hKsq : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (K * (Y-Real.sqrt 6 • V) * Kᴴ)^2 ≤ p^2 := by
      rw [hKNorm]
      exact (sq_le_sq₀ (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg _)
        hp).mpr (by simpa only [p] using hPolar)
    simp only [hK] at hPyth
    simp only [comparison, E0, C0, Y] at hSpan hPyth hKsq ⊢
    linarith [hSpan,hKsq]
  exact ⟨V,hV,by simpa only [Astar,q,p,E0] using hTotal⟩

/-- The no-grid polar error is strictly below 1/16, including the closed
nine-phase seed boundary. All numeric inequalities are exact. -/
private theorem grid_free_budget :
    let Astar : ℝ := min 2 (‖seedBlockE (-1)‖+1/32)
    let q : ℝ := (1/32)^2*(1+(Astar^2+6)/4)
    let p : ℝ := q/(Real.sqrt 6+Real.sqrt (6-q))
    ((Real.sqrt 6+Astar)/64)^2+p^2 < (1/16 : ℝ)^2 := by
  let Astar : ℝ := min 2 (‖seedBlockE (-1)‖+1/32)
  let q : ℝ := (1/32)^2*(1+(Astar^2+6)/4)
  let p : ℝ := q/(Real.sqrt 6+Real.sqrt (6-q))
  have hroot2 : Real.sqrt 2 ≤ 17/12 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
      Real.sqrt_nonneg 2]
  have hroot6 : Real.sqrt 6 ≤ 49/20 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num),
      Real.sqrt_nonneg 6]
  have hA0 : 0 ≤ Astar := le_min (by norm_num) (by positivity)
  have hA : Astar ≤ 29/20 := by
    have h := min_le_right (2 : ℝ) (‖seedBlockE (-1)‖+1/32)
    rw [E0_norm] at h
    dsimp [Astar]
    rw [E0_norm]
    linarith
  have hA2 : Astar ≤ 2 := min_le_left _ _
  have hAsq : Astar^2 ≤ 4 := by nlinarith
  have hq0 : 0 ≤ q := by
    dsimp [q]
    positivity
  have hq : q ≤ 7/2048 := by
    dsimp [q]
    nlinarith [hAsq]
  have hq6 : 0 ≤ 6-q := by linarith
  have hrootOther : 2 ≤ Real.sqrt (6-q) := by
    nlinarith [Real.sq_sqrt hq6, Real.sqrt_nonneg (6-q)]
  have hroot6lo : 2 ≤ Real.sqrt 6 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num),
      Real.sqrt_nonneg 6]
  have hden : 4 ≤ Real.sqrt 6+Real.sqrt (6-q) := by linarith
  have hdenPos : 0 < Real.sqrt 6+Real.sqrt (6-q) := by linarith
  have hp0 : 0 ≤ p := div_nonneg hq0 hdenPos.le
  have hp : p ≤ 1/1024 := by
    dsimp [p]
    apply (div_le_iff₀ hdenPos).mpr
    linarith
  have hxs0 : 0 ≤ (Real.sqrt 6+Astar)/64 := by positivity
  have hxs : (Real.sqrt 6+Astar)/64 ≤ 39/640 := by linarith
  have hstrict : (39/640 : ℝ)^2+(1/1024 : ℝ)^2 < (1/16 : ℝ)^2 := by
    norm_num
  have hsq : ((Real.sqrt 6+Astar)/64)^2+p^2 ≤
      (39/640 : ℝ)^2+(1/1024 : ℝ)^2 := by nlinarith
  exact hsq.trans_lt hstrict

/-- The already-proved direct polar comparison actually lies in the
strict Frobenius 1/16 ball, without choosing any angular midpoint. -/
theorem grid_free_polar_close
    (H : Matrix (Fin 6) (Fin 6) ℂ) (s : Fin 9 → ℝ)
    (hColumn : Hᴴ*H=(6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hRow : H*Hᴴ=(6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hEnergy : (∑ k, s k^2) ≤ (1/32 : ℝ)^2)
    (hE : completionBlockE H = seedBlockE
      ((-1 : ℂ)*Complex.exp (Complex.I*(s 0 : ℂ))))
    (hB : completionBlockB H = seedBlockB (fun j : Fin 4 => signs j*
      Complex.exp (Complex.I*(s (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC H = seedBlockC (fun i : Fin 4 => signs i*
      Complex.exp (Complex.I*(s (Fin.natAdd 4 i).succ : ℂ)))) :
    ∃ V : Matrix (Fin 2) (Fin 2) ℂ,
      V ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockD H-comparison V)<1/16 := by
  obtain ⟨V,hV,hSq⟩ :=
    grid_free_polar_square H s hColumn hRow hEnergy hE hB hC
  have hSmall := grid_free_budget
  have hNonneg := QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg
    (completionBlockD H-comparison V)
  refine ⟨V,hV,?_⟩
  dsimp only at hSq hSmall
  nlinarith [hSq,hSmall,hNonneg]

end QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed
