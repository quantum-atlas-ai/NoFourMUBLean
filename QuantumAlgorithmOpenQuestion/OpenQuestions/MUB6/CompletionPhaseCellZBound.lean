import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.CompletionTwoSpanBound
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.PolarComparator
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.UnitaryCellTaylorCover
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
open QuantumAlgorithm.Concepts.SketchSpectral.EvenSvtCore
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithm.OpenQuestions.MUB6

/-- Actual shared phase energy produces a polar comparator and genuine finite
cell indices, whose midpoint comparison obeys the full conditional `z` bound. -/
theorem completion_phase_cell_z_bound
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
    (hKernel : seedBlockB b * KB = 0)
    (hInverse : seedBlockB b * GB = (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (hRange : GB * seedBlockB b =
      (1 : Matrix (Fin 4) (Fin 4) ℂ) - KB * KBᴴ)
    (hProjection : GC * (seedBlockC c)ᴴ =
      (1 : Matrix (Fin 4) (Fin 4) ℂ) - KC * KCᴴ)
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
    let m := min mB mC
    let q := Rs ^ 2 * (1 + (Astar ^ 2 + 6) / mC ^ 2)
    q < 6 →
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
        let Dcomparison := -((seedBlockC c) * (seedBlockE a)ᴴ * GBᴴ) +
          (Real.sqrt 6 : ℝ) • (KC * U * KBᴴ)
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (V - U) ≤ Real.sqrt 6 * h ∧
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockD H - Dcomparison) ≤
          Real.sqrt ((Rs * (Real.sqrt 6 + Astar) / m) ^ 2 + (6 * h + p) ^ 2) := by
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
  let m := min mB mC
  let q := Rs ^ 2 * (1 + (Astar ^ 2 + 6) / mC ^ 2)
  change q < 6 → _
  intro hq
  let p := q / (Real.sqrt 6 + Real.sqrt (6 - q))
  let h := Real.pi / (N : ℝ)
  let Y := KCᴴ * completionBlockD H * KB
  let k := Real.sqrt (6 : ℝ)
  have hk : 0 ≤ k := Real.sqrt_nonneg 6
  have hkSq : k ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hh : 0 ≤ h := div_nonneg Real.pi_pos.le (Nat.cast_nonneg N)
  have hDeficit :
      ((6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Yᴴ * Y).PosSemidef ∧
      ((6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Yᴴ * Y).trace.re ≤ q :=
    completion_phase_deficit_trace_bound H a b c s Rs mC KB KC GC
      ha hb hc hRs hEnergy hmC hColumn hRow hKB hKC hKernel hProjection hGC
      hE hB hC
  obtain ⟨V, hV, hPolar⟩ := polar_deficit_comparator Y
    (a := 6) (q := q) (by norm_num) hDeficit.1 hDeficit.2 hq
  have hPolarBound : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Y - k • V) ≤ p := hPolar
  have hp : 0 ≤ p :=
    (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg (Y - k • V)).trans hPolarBound
  obtain ⟨ja, jt, jb, jc, x, y, z, w, _, _, _, _, _, hCell, _⟩ :=
    unitary_uniform_cell_taylor_cover N V hN hfour hV
  let alpha := 2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / (N : ℝ))
  let theta := 2 * Real.pi * (((jt.val : ℝ) + 1 / 2) / (N : ℝ))
  let beta := 2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / (N : ℝ))
  let gamma := 2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / (N : ℝ))
  let U := unitaryRadianMatrix alpha theta beta gamma
  let Dcomparison := -((seedBlockC c) * (seedBlockE a)ᴴ * GBᴴ) +
    k • (KC * U * KBᴴ)
  let Z := completionBlockD H - Dcomparison
  let PK := KB * KBᴴ
  let PB := (1 : Matrix (Fin 4) (Fin 4) ℂ) - PK
  let PC := (1 : Matrix (Fin 4) (Fin 4) ℂ) - KC * KCᴴ
  let dE := completionBlockE H - seedBlockE a
  let dB := completionBlockB H - seedBlockB b
  let dC := completionBlockC H - seedBlockC c
  have hVU : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (V - U) ≤ k * h := hCell
  have hm : 0 < m := lt_min_iff.mpr ⟨hmB, hmC⟩
  have hInvB : 1 / mB ≤ 1 / m :=
    one_div_le_one_div_of_le hm (min_le_left mB mC)
  have hInvC : 1 / mC ≤ 1 / m :=
    one_div_le_one_div_of_le hm (min_le_right mB mC)
  have hANonneg : 0 ≤ Astar :=
    le_min (by norm_num) (add_nonneg (norm_nonneg (seedBlockE a)) hRs)
  have hCenterCap : ‖seedBlockE a‖ ≤ 2 := by
    have h0 := seed_phase_operator_bound a (fun _ : Fin 9 => 0) 0
      ha (by norm_num) (by simp)
    have h0' : ‖seedBlockE a‖ ≤ min 2 (‖seedBlockE a‖ + 0) := by
      simpa using h0
    exact h0'.trans (min_le_left _ _)
  have hCenter : ‖seedBlockE a‖ ≤ Astar :=
    le_min hCenterCap (le_add_of_nonneg_right hRs)
  have hActualE : ‖completionBlockE H‖ ≤ Astar := by
    rw [hE]
    exact seed_phase_operator_bound a s Rs ha hRs hEnergy
  have hErrEnergy :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dE ^ 2 +
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dB ^ 2 +
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dC ^ 2 ≤ Rs ^ 2 := by
    dsimp only [dE, dB, dC]
    rw [hE, hB, hC]
    exact (seed_block_displacement_sq_bound a b c s ha hb hc).trans hEnergy
  have hSpans :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Z * PB) ^ 2 +
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (PC * Z * PK) ^ 2 ≤
        ((k + Astar) / m) ^ 2 *
          (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dE ^ 2 +
            QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dB ^ 2 +
            QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dC ^ 2) :=
    completion_two_span_square_bound H (seedBlockE a) (seedBlockB b) (seedBlockC c)
      KB KC GB GC U m Astar hColumn hRow hKB hKC hKernel hInverse hRange hProjection
      hm hANonneg hCenter hActualE (hGB.trans hInvB) (hGC.trans hInvC)
  have hSpanEnergy :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Z * PB) ^ 2 +
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (PC * Z * PK) ^ 2 ≤
        (Rs * (k + Astar) / m) ^ 2 := by
    calc
      _ ≤ ((k + Astar) / m) ^ 2 *
          (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dE ^ 2 +
            QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dB ^ 2 +
            QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dC ^ 2) := hSpans
      _ ≤ ((k + Astar) / m) ^ 2 * Rs ^ 2 :=
        mul_le_mul_of_nonneg_left hErrEnergy (sq_nonneg _)
      _ = _ := by ring
  have hPieces := completion_comparison_piece_identities H
    (seedBlockE a) (seedBlockB b) (seedBlockC c) KB KC GB GC U
    hColumn hRow hKB hKC hKernel hInverse hRange hProjection
  have hKPiece :
      ((1 : Matrix (Fin 4) (Fin 4) ℂ) - PC) * Z * PK =
        KC * (Y - k • U) * KBᴴ := hPieces.2.2.1
  have hPythagoras : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius Z ^ 2 =
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Z * PB) ^ 2 +
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (PC * Z * PK) ^ 2 +
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
          (((1 : Matrix (Fin 4) (Fin 4) ℂ) - PC) * Z * PK) ^ 2 := hPieces.2.2.2.2
  have hKBRight : KBᴴ * (KBᴴ)ᴴ = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact hKB
  have hKNorm : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (((1 : Matrix (Fin 4) (Fin 4) ℂ) - PC) * Z * PK) =
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Y - k • U) := by
    rw [hKPiece, QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_right _ _ hKBRight,
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_left _ _ hKC]
  have hScaleIdentity : k • (V - U) =
      (k • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (V - U) := by
    rw [Matrix.smul_mul, Matrix.one_mul]
  have hScalarNorm : ‖k • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ = k := by
    simp [norm_smul, Real.norm_of_nonneg hk]
  have hScaleBound : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (k • (V - U)) ≤ 6 * h := by
    calc
      _ = QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
          ((k • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (V - U)) :=
        congrArg QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius hScaleIdentity
      _ ≤ ‖k • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ *
          QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (V - U) :=
        (frobenius_operator_mul_bounds (k • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (V - U)).1
      _ = k * QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (V - U) := by rw [hScalarNorm]
      _ ≤ k * (k * h) := mul_le_mul_of_nonneg_left hVU hk
      _ = 6 * h := by rw [← mul_assoc, ← pow_two, hkSq]
  have hResidualIdentity : Y - k • U = (Y - k • V) + k • (V - U) := by
    rw [smul_sub]
    abel
  have hResidual : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Y - k • U) ≤ p + 6 * h := by
    calc
      _ = QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius ((Y - k • V) + k • (V - U)) :=
        congrArg QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius hResidualIdentity
      _ ≤ QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Y - k • V) +
          QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (k • (V - U)) :=
        QuantumAlgorithm.Concepts.SketchSpectral.EvenSvtCore.frobenius_add_bound _ _
      _ ≤ p + 6 * h := add_le_add hPolarBound hScaleBound
  have hKBound : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (((1 : Matrix (Fin 4) (Fin 4) ℂ) - PC) * Z * PK) ≤ 6 * h + p := by
    rw [hKNorm]
    simpa only [add_comm] using hResidual
  have hKBoundSq : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (((1 : Matrix (Fin 4) (Fin 4) ℂ) - PC) * Z * PK) ^ 2 ≤ (6 * h + p) ^ 2 :=
    (sq_le_sq₀ (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg _)
      (add_nonneg (mul_nonneg (by norm_num) hh) hp)).mpr hKBound
  have hZSq : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius Z ^ 2 ≤
      (Rs * (k + Astar) / m) ^ 2 + (6 * h + p) ^ 2 := by
    rw [hPythagoras]
    exact add_le_add hSpanEnergy hKBoundSq
  refine ⟨V, hV, hPolarBound, ja, jt, jb, jc, ?_⟩
  change QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (V - U) ≤ k * h ∧
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius Z ≤
      Real.sqrt ((Rs * (k + Astar) / m) ^ 2 + (6 * h + p) ^ 2)
  exact ⟨hVU, Real.le_sqrt_of_sq_le hZSq⟩

end QuantumAlgorithm.OpenQuestions.MUB6
