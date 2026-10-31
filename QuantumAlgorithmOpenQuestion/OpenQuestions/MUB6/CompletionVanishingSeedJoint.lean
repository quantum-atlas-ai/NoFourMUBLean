import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.ActualSeedFrames
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.CompletionComparisonJointConsumer
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb

/-!
# Vanishing-seed joint cell with derived certificates

The joint same-witness consumer keeps its center certificates as explicit
premises.  For an exact vanishing seed every one of them is now *derived* from
the G56 canonical construction: the public output carries the Gram-inverse
formulas `GB = B0ᴴ (B0 B0ᴴ)⁻¹` and `GC = C0 (C0ᴴ C0)⁻¹` literally, together
with both kernel conditions, the range projection, the inverse identities and
the uniform margins `‖GB‖, ‖GC‖ ≤ 1/√2`; only the vanishing sums are supplied.
A uniform radius remark keeps the deficit threshold at the sharper
vanishing-seed margin `mB = mC = √2`: any `Rs < 1` gives `q < 6`.

This remains a conditional geometric composition: no accepted cover, no
four-basis exclusion, and approximate stored centers are not certified by the
exact seed equation.
-/

set_option autoImplicit false

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace QuantumAlgorithm.OpenQuestions.MUB6

/-- Uniform radius margin at the vanishing-seed scale `mB = mC = √2`: the cap
`Astar ≤ 2` alone bounds the deficit threshold by `6 · Rs²`, so any radius
below one keeps `q < 6`. -/
theorem vanishing_seed_joint_q_lt_of_lt_one
    (a : ℂ) (Rs : ℝ) (hRs : 0 ≤ Rs) (hlt : Rs < 1) :
    Rs ^ 2 * (1 + ((min (2 : ℝ) (‖seedBlockE a‖ + Rs)) ^ 2 + 6) /
      (Real.sqrt 2) ^ 2) < 6 := by
  have hA : (min (2 : ℝ) (‖seedBlockE a‖ + Rs)) ≤ (2 : ℝ) := min_le_left _ _
  have hmin0 : (0 : ℝ) ≤ min (2 : ℝ) (‖seedBlockE a‖ + Rs) :=
    le_min (by norm_num) (by linarith [norm_nonneg (seedBlockE a), hRs])
  have hAsq : (min (2 : ℝ) (‖seedBlockE a‖ + Rs)) ^ 2 ≤ (4 : ℝ) := by
    nlinarith [hmin0, hA]
  have hsq : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hdiv : ((min (2 : ℝ) (‖seedBlockE a‖ + Rs)) ^ 2 + 6) /
      (Real.sqrt 2) ^ 2 ≤ (5 : ℝ) := by
    rw [hsq, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hmul : Rs ^ 2 * (1 + ((min (2 : ℝ) (‖seedBlockE a‖ + Rs)) ^ 2 + 6) /
      (Real.sqrt 2) ^ 2) ≤ Rs ^ 2 * (6 : ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg Rs)
  nlinarith [hRs, hlt, sq_nonneg Rs]

/-- The joint same-witness cell and operator bounds at a genuine vanishing
seed.  Every certificate premise of `completion_phase_cell_z_and_operator_bounds`
is derived from the G56 construction; the canonical Gram-inverse formulas stay
visible in the public output, and both margins specialize to `√2`.  The kernel
frames remain existential (G56 obtains them by choice); no witness is assumed
and no bound is an input. -/
theorem completion_joint_cell_of_vanishing_seed
    (H : Matrix (Fin 6) (Fin 6) ℂ) (a : ℂ) (b c : Fin 4 → ℂ) (s : Fin 9 → ℝ)
    (Rs : ℝ) (N : ℕ)
    (ha : Complex.normSq a = 1)
    (hb : ∀ j, Complex.normSq (b j) = 1)
    (hc : ∀ i, Complex.normSq (c i) = 1)
    (hbSum : 1 + a + ∑ i : Fin 4, b i = 0)
    (hcSum : 1 + a + ∑ i : Fin 4, c i = 0)
    (hColumn : Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hRow : H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hRs : 0 ≤ Rs) (hEnergy : (∑ k, s k ^ 2) ≤ Rs ^ 2)
    (hN : 0 < N) (hfour : 4 ∣ N)
    (hq : Rs ^ 2 * (1 + ((min (2 : ℝ) (‖seedBlockE a‖ + Rs)) ^ 2 + 6) /
      (Real.sqrt 2) ^ 2) < 6)
    (hE : completionBlockE H = seedBlockE
      (a * Complex.exp (Complex.I * (s 0 : ℂ))))
    (hB : completionBlockB H = seedBlockB (fun j : Fin 4 => b j * Complex.exp
      (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC H = seedBlockC (fun i : Fin 4 => c i * Complex.exp
      (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ)))) :
    ∃ KB KC : Matrix (Fin 4) (Fin 2) ℂ,
      KBᴴ * KB = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      KCᴴ * KC = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      seedBlockB b * KB = 0 ∧ (seedBlockC c)ᴴ * KC = 0 ∧
      let GB : Matrix (Fin 4) (Fin 2) ℂ :=
        (seedBlockB b)ᴴ * ((seedBlockB b) * (seedBlockB b)ᴴ)⁻¹
      let GC : Matrix (Fin 4) (Fin 2) ℂ :=
        (seedBlockC c) * ((seedBlockC c)ᴴ * seedBlockC c)⁻¹
      seedBlockB b * GB = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (seedBlockC c)ᴴ * GC = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      GB * seedBlockB b = (1 : Matrix (Fin 4) (Fin 4) ℂ) - KB * KBᴴ ∧
      GC * (seedBlockC c)ᴴ = (1 : Matrix (Fin 4) (Fin 4) ℂ) - KC * KCᴴ ∧
      ‖GB‖ ≤ 1 / Real.sqrt 2 ∧ ‖GC‖ ≤ 1 / Real.sqrt 2 ∧
      let Astar := min (2 : ℝ) (‖seedBlockE a‖ + Rs)
      let q := Rs ^ 2 * (1 + (Astar ^ 2 + 6) / (Real.sqrt 2) ^ 2)
      let m := min (Real.sqrt 2) (Real.sqrt 2)
      let p := q / (Real.sqrt 6 + Real.sqrt (6 - q))
      let h := Real.pi / (N : ℝ)
      let Y := KCᴴ * completionBlockD H * KB
      ∃ V : Matrix (Fin 2) (Fin 2) ℂ,
        V ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Y - (Real.sqrt 6 : ℝ) • V) ≤ p ∧
        ∃ ja : Fin (N / 2), ∃ jt : Fin (N / 4), ∃ jb jc : Fin N,
          let alpha := 2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / (N : ℝ))
          let t := 2 * Real.pi * (((jt.val : ℝ) + 1 / 2) / (N : ℝ))
          let beta := 2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / (N : ℝ))
          let gamma := 2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / (N : ℝ))
          let U := unitaryRadianMatrix alpha t beta gamma
          let E0 := seedBlockE a
          let C0 := seedBlockC c
          let PK := KB * KBᴴ
          let D := -(C0 * E0ᴴ * GBᴴ) +
            (Real.sqrt 6 : ℝ) • (KC * U * KBᴴ)
          let R : Matrix (Fin 4) (Fin 6) ℂ :=
            (Matrix.fromCols C0 D).submatrix id
              (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6).symm
          U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
          QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (V - U) ≤ Real.sqrt 6 * h ∧
          QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockD H - D) ≤
            Real.sqrt ((Rs * (Real.sqrt 6 + Astar) / m) ^ 2 + (6 * h + p) ^ 2) ∧
          ‖R‖ ≤ max (Real.sqrt 6)
            (‖C0‖ * Real.sqrt (1 + (‖E0‖ / Real.sqrt 2) ^ 2)) ∧
          ‖D‖ ≤ max (Real.sqrt 6) (‖C0‖ * ‖E0‖ / Real.sqrt 2) ∧
          ‖D * PK‖ = Real.sqrt 6 := by
  -- G56: the ten certificates of the exact vanishing seed.
  obtain ⟨KB, KC, hKB, hKC, hKernel, hCRange, hBGB, hCtGC, hGBB0, hGCC0, hGBN,
    hGCN⟩ := vanishing_seed_frame_certificates a b c ha hb hc hbSum hcSum
  refine ⟨KB, KC, hKB, hKC, hKernel, hCRange, hBGB, hCtGC, hGBB0, hGCC0, hGBN,
    hGCN, ?_⟩
  -- The joint same-witness consumer at the canonical frames and margins √2.
  exact completion_phase_cell_z_and_operator_bounds H a b c s Rs
    (Real.sqrt 2) (Real.sqrt 2) KB KC
    ((seedBlockB b)ᴴ * ((seedBlockB b) * (seedBlockB b)ᴴ)⁻¹)
    ((seedBlockC c) * ((seedBlockC c)ᴴ * seedBlockC c)⁻¹)
    N ha hb hc hRs hEnergy
    (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (by norm_num))
    hN hfour hColumn hRow hKB hKC hCRange hGCC0 hKernel hBGB rfl hGBN hGCN
    hE hB hC hq

end QuantumAlgorithm.OpenQuestions.MUB6
