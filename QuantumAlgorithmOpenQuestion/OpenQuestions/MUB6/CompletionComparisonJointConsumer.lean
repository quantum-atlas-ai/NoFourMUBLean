import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.CompletionComparisonMidpointConsumer
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb

/-! A single generated cell retains both the G53 distance evidence and G57
operator bounds. This is a conditional geometric composition, not an accepted
cell, seed cover, or four-basis exclusion. The original midpoint API remains. -/

set_option autoImplicit false
open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace QuantumAlgorithm.OpenQuestions.MUB6

/-- The polar witness, finite cell, comparison distance and all operator bounds
refer to the same H, centers, frames and midpoint. No independent existential
witnesses are combined and no final distance or operator bound is an input. -/
theorem completion_phase_cell_z_and_operator_bounds
    (H : Matrix (Fin 6) (Fin 6) ℂ)
    (a : ℂ) (b c : Fin 4 → ℂ) (s : Fin 9 → ℝ)
    (Rs mB mC : ℝ) (KB KC GB GC : Matrix (Fin 4) (Fin 2) ℂ) (N : ℕ)
    (ha : Complex.normSq a = 1)
    (hb : ∀ j, Complex.normSq (b j) = 1)
    (hc : ∀ i, Complex.normSq (c i) = 1)
    (hRs : 0 ≤ Rs) (hEnergy : (∑ k, s k ^ 2) ≤ Rs ^ 2)
    (hmB : 0 < mB) (hmC : 0 < mC) (hN : 0 < N) (hfour : 4 ∣ N)
    (hColumn : Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hRow : H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hKB : KBᴴ * KB = (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (hKC : KCᴴ * KC = (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (hCRange : (seedBlockC c)ᴴ * KC = 0)
    (hProjection : GC * (seedBlockC c)ᴴ =
      (1 : Matrix (Fin 4) (Fin 4) ℂ) - KC * KCᴴ)
    (hKernel : seedBlockB b * KB = 0)
    (hInverse : seedBlockB b * GB = (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (hGBFormula : GB = (seedBlockB b)ᴴ * (seedBlockB b * (seedBlockB b)ᴴ)⁻¹)
    (hGB : ‖GB‖ ≤ 1 / mB) (hGC : ‖GC‖ ≤ 1 / mC) :
    let a' := a * Complex.exp (Complex.I * (s 0 : ℂ))
    let b' := fun j : Fin 4 => b j * Complex.exp
      (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))
    let c' := fun i : Fin 4 => c i * Complex.exp
      (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ))
    completionBlockE H = seedBlockE a' →
    completionBlockB H = seedBlockB b' →
    completionBlockC H = seedBlockC c' →
    let Astar := min (2 : ℝ) (‖seedBlockE a‖ + Rs)
    let q := Rs ^ 2 * (1 + (Astar ^ 2 + 6) / mC ^ 2)
    q < 6 →
    let m := min mB mC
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
        let D := -(C0 * E0ᴴ * GBᴴ) + (Real.sqrt 6 : ℝ) • (KC * U * KBᴴ)
        let R : Matrix (Fin 4) (Fin 6) ℂ :=
          (Matrix.fromCols C0 D).submatrix id
            (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6).symm
        U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (V - U) ≤ Real.sqrt 6 * h ∧
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockD H - D) ≤
          Real.sqrt ((Rs * (Real.sqrt 6 + Astar) / m) ^ 2 + (6 * h + p) ^ 2) ∧
        ‖R‖ ≤ max (Real.sqrt 6)
          (‖C0‖ * Real.sqrt (1 + (‖E0‖ / mB) ^ 2)) ∧
        ‖D‖ ≤ max (Real.sqrt 6) (‖C0‖ * ‖E0‖ / mB) ∧
        ‖D * PK‖ = Real.sqrt 6 := by
  -- G54 conditional bridge: the GB formula yields the G53 range projection.
  have hRange : GB * seedBlockB b =
      (1 : Matrix (Fin 4) (Fin 4) ℂ) - KB * KBᴴ := by
    have hG : GB = (seedBlockB b)ᴴ *
        (((seedBlockB b)ᴴ)ᴴ * (seedBlockB b)ᴴ)⁻¹ := by
      simpa only [Matrix.conjTranspose_conjTranspose] using hGBFormula
    have hMG : ((seedBlockB b)ᴴ)ᴴ * GB = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rwa [Matrix.conjTranspose_conjTranspose]
    have hMK : ((seedBlockB b)ᴴ)ᴴ * KB = (0 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rwa [Matrix.conjTranspose_conjTranspose]
    have hcerts := column_frame_kernel_complement_of_certificates
      ((seedBlockB b)ᴴ) GB KB hG hMG hKB hMK
    simpa only [Matrix.conjTranspose_conjTranspose] using hcerts
  -- Unfold the phase lets and discharge the three phase matches.
  let a' := a * Complex.exp (Complex.I * (s 0 : ℂ))
  let b' := fun j : Fin 4 => b j * Complex.exp
    (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))
  let c' := fun i : Fin 4 => c i * Complex.exp
    (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ))
  change completionBlockE H = seedBlockE a' →
    completionBlockB H = seedBlockB b' →
    completionBlockC H = seedBlockC c' → _
  intro hE hB hC
  let Astar := min (2 : ℝ) (‖seedBlockE a‖ + Rs)
  let q := Rs ^ 2 * (1 + (Astar ^ 2 + 6) / mC ^ 2)
  change q < 6 → _
  intro hq
  -- G53: the real generated four indices and midpoint U.
  have h53 := completion_phase_cell_z_bound H a b c s Rs mB mC KB KC GB GC N
    ha hb hc hRs hEnergy hmB hmC hN hfour hColumn hRow hKB hKC
    hKernel hInverse hRange hProjection hGB hGC
  have h53' := h53 hE hB hC hq
  -- Keep every G53 witness and both distance bounds, not merely its indices.
  obtain ⟨V, hV, hPolar, ja, jt, jb, jc, hCell, hz⟩ := h53'
  -- The genuine generated midpoint.
  let alpha := 2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / (N : ℝ))
  let t := 2 * Real.pi * (((jt.val : ℝ) + 1 / 2) / (N : ℝ))
  let beta := 2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / (N : ℝ))
  let gamma := 2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / (N : ℝ))
  let U := unitaryRadianMatrix alpha t beta gamma
  -- G55: real membership of the generated midpoint.
  have hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    unitary_radian_matrix_mem_unitary alpha t beta gamma
  -- G57: the three source operator bounds at that U.
  have h57 := completion_comparison_operator_bounds
    (seedBlockE a) (seedBlockB b) (seedBlockC c) KB KC GB U mB
    hKB hKC hKernel hCRange hGBFormula hU hmB hGB
  exact ⟨V, hV, hPolar, ja, jt, jb, jc, hU, hCell, hz, h57⟩

end QuantumAlgorithm.OpenQuestions.MUB6
