import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.CompletionDeficit
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SeedBlockDisplacement
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.ProjectedCompletionIdentity
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SeedOperatorBound
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.CompletionOperatorBound
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.FrobeniusOperatorProduct
import QuantumAlgorithm.OpenQuestions.MultivarQsp.EncodingCore.AncillaErrorLaws.AncillaErrorLaws
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open QuantumAlgorithm.Concepts.SketchSpectral.EvenSvtCore
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb
open QuantumAlgorithm.OpenQuestions.MultivarQsp.EncodingCore

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithm.OpenQuestions.MUB6

private theorem completion_phase_pair_energy
    (a : ℂ) (b c : Fin 4 → ℂ) (s : Fin 9 → ℝ) (Rs : ℝ)
    (ha : Complex.normSq a = 1)
    (hb : ∀ j, Complex.normSq (b j) = 1)
    (hc : ∀ j, Complex.normSq (c j) = 1)
    (hEnergy : (∑ k, s k ^ 2) ≤ Rs ^ 2) :
    let b' := fun j : Fin 4 => b j * Complex.exp
      (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))
    let c' := fun j : Fin 4 => c j * Complex.exp
      (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (seedBlockB b' - seedBlockB b) ^ 2 +
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (seedBlockC c' - seedBlockC c) ^ 2 ≤
        Rs ^ 2 := by
  let a' : ℂ := a * Complex.exp (Complex.I * (s 0 : ℂ))
  let b' : Fin 4 → ℂ := fun j => b j * Complex.exp
    (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))
  let c' : Fin 4 → ℂ := fun j => c j * Complex.exp
    (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))
  let e : ℝ := QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (seedBlockE a' - seedBlockE a)
  let beta : ℝ := QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (seedBlockB b' - seedBlockB b)
  let gamma : ℝ := QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (seedBlockC c' - seedBlockC c)
  have hSeed : e ^ 2 + beta ^ 2 + gamma ^ 2 ≤ ∑ k, s k ^ 2 :=
    seed_block_displacement_sq_bound a b c s ha hb hc
  have hDrop : beta ^ 2 + gamma ^ 2 ≤ e ^ 2 + beta ^ 2 + gamma ^ 2 := by
    have he : 0 ≤ e ^ 2 := sq_nonneg e
    linarith
  change beta ^ 2 + gamma ^ 2 ≤ Rs ^ 2
  exact (hDrop.trans hSeed).trans hEnergy

private theorem completion_frobenius_right_contract {m n p : ℕ}
    (M : Matrix (Fin m) (Fin n) ℂ) (K : Matrix (Fin n) (Fin p) ℂ)
    (hK : ‖K‖ ≤ 1) :
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (M * K) ≤
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius M := by
  calc
    _ ≤ QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius M * ‖K‖ :=
      (frobenius_operator_mul_bounds M K).2
    _ ≤ QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius M * 1 :=
      mul_le_mul_of_nonneg_left hK (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg M)
    _ = _ := mul_one _

private theorem completion_cross_frobenius_bound
    (E : Matrix (Fin 2) (Fin 2) ℂ)
    (dB : Matrix (Fin 2) (Fin 4) ℂ) (dC : Matrix (Fin 4) (Fin 2) ℂ)
    (D : Matrix (Fin 4) (Fin 4) ℂ) (A : ℝ)
    (hE : ‖E‖ ≤ A) (hD : ‖D‖ ≤ Real.sqrt 6) :
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (-(Eᴴ * dB) - dCᴴ * D) ≤
      A * QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dB +
        Real.sqrt 6 * QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dC := by
  have hFirst : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Eᴴ * dB) ≤
      A * QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dB := by
    calc
      _ ≤ ‖Eᴴ‖ * QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dB :=
        (frobenius_operator_mul_bounds Eᴴ dB).1
      _ = ‖E‖ * QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dB := by
        rw [Matrix.l2_opNorm_conjTranspose]
      _ ≤ _ := mul_le_mul_of_nonneg_right hE
        (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg dB)
  have hSecond : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (dCᴴ * D) ≤
      Real.sqrt 6 * QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dC := by
    calc
      _ ≤ QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dCᴴ * ‖D‖ :=
        (frobenius_operator_mul_bounds dCᴴ D).2
      _ = QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dC * ‖D‖ := by
        rw [QuantumAlgorithm.Concepts.SketchSpectral.EvenSvtCore.frobenius_adjoint_eq]
      _ ≤ QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dC * Real.sqrt 6 :=
        mul_le_mul_of_nonneg_left hD (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg dC)
      _ = _ := mul_comm _ _
  calc
    _ = QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (-(Eᴴ * dB) + -(dCᴴ * D)) := by
      rw [sub_eq_add_neg]
    _ ≤ QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (-(Eᴴ * dB)) +
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (-(dCᴴ * D)) :=
      QuantumAlgorithm.Concepts.SketchSpectral.EvenSvtCore.frobenius_add_bound _ _
    _ = QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Eᴴ * dB) +
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (dCᴴ * D) := by
      rw [QuantumAlgorithm.Concepts.SketchSpectral.EvenSvtCore.frobenius_neg_eq,
        QuantumAlgorithm.Concepts.SketchSpectral.EvenSvtCore.frobenius_neg_eq]
    _ ≤ _ := add_le_add hFirst hSecond

/-- The cross displacement estimate reuses the established trace-bound
core and preserves the actual rectangular product directions. -/
theorem completion_cross_displacement_frobenius_bound
    (E : Matrix (Fin 2) (Fin 2) ℂ)
    (dB : Matrix (Fin 2) (Fin 4) ℂ) (dC : Matrix (Fin 4) (Fin 2) ℂ)
    (D : Matrix (Fin 4) (Fin 4) ℂ) (A : ℝ)
    (hE : ‖E‖ ≤ A) (hD : ‖D‖ ≤ Real.sqrt 6) :
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (-(Eᴴ * dB) - dCᴴ * D) ≤
      A * QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dB +
        Real.sqrt 6 * QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dC :=
  completion_cross_frobenius_bound E dB dC D A hE hD

private theorem completion_projected_frobenius_bound
    (GC : Matrix (Fin 4) (Fin 2) ℂ) (W : Matrix (Fin 2) (Fin 4) ℂ)
    (KB : Matrix (Fin 4) (Fin 2) ℂ) (mC L : ℝ)
    (hmC : 0 < mC) (hGC : ‖GC‖ ≤ 1 / mC) (hKB : ‖KB‖ ≤ 1)
    (hW : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius W ≤ L) :
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (GC * W * KB) ≤ L / mC := by
  calc
    _ ≤ QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (GC * W) :=
      completion_frobenius_right_contract (GC * W) KB hKB
    _ ≤ ‖GC‖ * QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius W :=
      (frobenius_operator_mul_bounds GC W).1
    _ ≤ (1 / mC) * QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius W :=
      mul_le_mul_of_nonneg_right hGC (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg W)
    _ ≤ (1 / mC) * L :=
      mul_le_mul_of_nonneg_left hW (div_nonneg zero_le_one hmC.le)
    _ = _ := by ring

private theorem completion_scalar_trace_bound
    (u v beta gamma A Rs mC : ℝ)
    (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (hb0 : 0 ≤ beta) (hc0 : 0 ≤ gamma)
    (hA0 : 0 ≤ A) (hmC : 0 < mC)
    (hEnergy : beta ^ 2 + gamma ^ 2 ≤ Rs ^ 2)
    (hu : u ≤ beta) (hv : v ≤ (A * beta + Real.sqrt 6 * gamma) / mC) :
    u ^ 2 + v ^ 2 ≤ Rs ^ 2 * (1 + (A ^ 2 + 6) / mC ^ 2) := by
  have hSqrt : (Real.sqrt (6 : ℝ)) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hCSIdentity :
      (A ^ 2 + 6) * (beta ^ 2 + gamma ^ 2) =
        (A * beta + Real.sqrt 6 * gamma) ^ 2 +
          (Real.sqrt 6 * beta - A * gamma) ^ 2 := by
    calc
      _ = (A ^ 2 + (Real.sqrt 6) ^ 2) * (beta ^ 2 + gamma ^ 2) := by
        rw [hSqrt]
      _ = _ := by ring
  have hCS : (A * beta + Real.sqrt 6 * gamma) ^ 2 ≤
      (A ^ 2 + 6) * (beta ^ 2 + gamma ^ 2) := by
    rw [hCSIdentity]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hL0 : 0 ≤ A * beta + Real.sqrt 6 * gamma :=
    add_nonneg (mul_nonneg hA0 hb0) (mul_nonneg (Real.sqrt_nonneg 6) hc0)
  have huSq : u ^ 2 ≤ beta ^ 2 := (sq_le_sq₀ hu0 hb0).mpr hu
  have hvSq : v ^ 2 ≤
      (A ^ 2 + 6) * (beta ^ 2 + gamma ^ 2) / mC ^ 2 := by
    calc
      _ ≤ ((A * beta + Real.sqrt 6 * gamma) / mC) ^ 2 :=
        (sq_le_sq₀ hv0 (div_nonneg hL0 hmC.le)).mpr hv
      _ = (A * beta + Real.sqrt 6 * gamma) ^ 2 / mC ^ 2 := div_pow _ _ _
      _ ≤ _ := div_le_div_of_nonneg_right hCS (sq_nonneg mC)
  have hCoeff : 0 ≤ 1 + (A ^ 2 + 6) / mC ^ 2 := by
    exact add_nonneg zero_le_one
      (div_nonneg (by positivity : 0 ≤ A ^ 2 + 6) (sq_nonneg mC))
  calc
    _ ≤ beta ^ 2 + (A ^ 2 + 6) * (beta ^ 2 + gamma ^ 2) / mC ^ 2 :=
      add_le_add huSq hvSq
    _ ≤ (beta ^ 2 + gamma ^ 2) +
        (A ^ 2 + 6) * (beta ^ 2 + gamma ^ 2) / mC ^ 2 :=
      add_le_add (le_add_of_nonneg_right (sq_nonneg gamma)) le_rfl
    _ = (beta ^ 2 + gamma ^ 2) * (1 + (A ^ 2 + 6) / mC ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hEnergy hCoeff

/-- The actual completion deficit is positive, and the two compressed errors
spend the shared nine-phase energy with the certified center inverse bound.
No small-radius or `q < 6` condition is needed for this trace estimate. -/
theorem completion_phase_deficit_trace_bound
    (H : Matrix (Fin 6) (Fin 6) ℂ)
    (a : ℂ) (b c : Fin 4 → ℂ) (s : Fin 9 → ℝ) (Rs mC : ℝ)
    (KB KC GC : Matrix (Fin 4) (Fin 2) ℂ)
    (ha : Complex.normSq a = 1)
    (hb : ∀ j, Complex.normSq (b j) = 1)
    (hc : ∀ j, Complex.normSq (c j) = 1)
    (hRs : 0 ≤ Rs) (hEnergy : (∑ k, s k ^ 2) ≤ Rs ^ 2) (hmC : 0 < mC)
    (hColumn : Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hRow : H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hKB : KBᴴ * KB = 1) (hKC : KCᴴ * KC = 1)
    (hKernel : seedBlockB b * KB = 0)
    (hProjection : GC * (seedBlockC c)ᴴ =
      (1 : Matrix (Fin 4) (Fin 4) ℂ) - KC * KCᴴ)
    (hGC : ‖GC‖ ≤ 1 / mC) :
    let a' := a * Complex.exp (Complex.I * (s 0 : ℂ))
    let b' := fun j : Fin 4 => b j * Complex.exp
      (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))
    let c' := fun j : Fin 4 => c j * Complex.exp
      (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))
    completionBlockE H = seedBlockE a' →
    completionBlockB H = seedBlockB b' →
    completionBlockC H = seedBlockC c' →
    let Astar := min (2 : ℝ) (‖seedBlockE a‖ + Rs)
    let Y := KCᴴ * completionBlockD H * KB
    let Q := (6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Yᴴ * Y
    Q.PosSemidef ∧
      Q.trace.re ≤ Rs ^ 2 * (1 + (Astar ^ 2 + 6) / mC ^ 2) := by
  let a' : ℂ := a * Complex.exp (Complex.I * (s 0 : ℂ))
  let b' : Fin 4 → ℂ := fun j => b j * Complex.exp
    (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))
  let c' : Fin 4 → ℂ := fun j => c j * Complex.exp
    (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))
  change completionBlockE H = seedBlockE a' →
    completionBlockB H = seedBlockB b' →
    completionBlockC H = seedBlockC c' → _
  intro hE hB hC
  let E : Matrix (Fin 2) (Fin 2) ℂ := completionBlockE H
  let B : Matrix (Fin 2) (Fin 4) ℂ := completionBlockB H
  let C : Matrix (Fin 4) (Fin 2) ℂ := completionBlockC H
  let D : Matrix (Fin 4) (Fin 4) ℂ := completionBlockD H
  let dB : Matrix (Fin 2) (Fin 4) ℂ := B - seedBlockB b
  let dC : Matrix (Fin 4) (Fin 2) ℂ := C - seedBlockC c
  let P : Matrix (Fin 4) (Fin 4) ℂ := 1 - KC * KCᴴ
  let W : Matrix (Fin 2) (Fin 4) ℂ := -(Eᴴ * dB) - dCᴴ * D
  let Astar : ℝ := min 2 (‖seedBlockE a‖ + Rs)
  let beta : ℝ := QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dB
  let gamma : ℝ := QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dC
  let Y : Matrix (Fin 2) (Fin 2) ℂ := KCᴴ * D * KB
  let Q : Matrix (Fin 2) (Fin 2) ℂ := (6 : ℝ) • 1 - Yᴴ * Y
  change Q.PosSemidef ∧ Q.trace.re ≤
    Rs ^ 2 * (1 + (Astar ^ 2 + 6) / mC ^ 2)
  have hPhaseEnergy :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (seedBlockB b' - seedBlockB b) ^ 2 +
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (seedBlockC c' - seedBlockC c) ^ 2 ≤
          Rs ^ 2 := completion_phase_pair_energy a b c s Rs ha hb hc hEnergy
  have hPairEnergy : beta ^ 2 + gamma ^ 2 ≤ Rs ^ 2 := by
    change QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (completionBlockB H - seedBlockB b) ^ 2 +
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (completionBlockC H - seedBlockC c) ^ 2 ≤
        Rs ^ 2
    rw [hB, hC]
    exact hPhaseEnergy
  have hKBNorm : ‖KB‖ ≤ 1 := QuantumAlgorithm.OpenQuestions.MultivarQsp.EncodingCore.isometry_norm_le hKB
  have hBKernel : B * KB = dB * KB := by
    dsimp only [dB]
    rw [Matrix.sub_mul, hKernel, sub_zero]
  have hFirstError : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (B * KB) ≤ beta := by
    rw [hBKernel]
    exact completion_frobenius_right_contract dB KB hKBNorm
  have hENorm : ‖E‖ ≤ Astar := by
    change ‖completionBlockE H‖ ≤ min 2 (‖seedBlockE a‖ + Rs)
    rw [hE]
    exact seed_phase_operator_bound a s Rs ha hRs hEnergy
  have hDNorm : ‖D‖ ≤ Real.sqrt 6 :=
    completion_block_operator_bound H hColumn hRow
  have hANonneg : 0 ≤ Astar :=
    le_min (by norm_num) (add_nonneg (norm_nonneg (seedBlockE a)) hRs)
  have hWBound : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius W ≤
      Astar * beta + Real.sqrt 6 * gamma :=
    completion_cross_frobenius_bound E dB dC D Astar hENorm hDNorm
  have hProjected : P * D * KB = GC * W * KB :=
    completion_center_projected_identity H (seedBlockB b) (seedBlockC c)
      KB KC GC hColumn hRow hKernel hProjection
  have hSecondError : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (P * D * KB) ≤
      (Astar * beta + Real.sqrt 6 * gamma) / mC := by
    rw [hProjected]
    exact completion_projected_frobenius_bound GC W KB mC
      (Astar * beta + Real.sqrt 6 * gamma) hmC hGC hKBNorm hWBound
  have hBlocks : Bᴴ * B + Dᴴ * D =
      (6 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) :=
    (completion_actual_block_grams H hColumn hRow).2.1
  have hDeficit := completion_deficit_gram B D KB KC hKB hKC hBlocks
  have hPSD : Q.PosSemidef := hDeficit.2.1
  have hTrace : Q.trace.re =
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (B * KB) ^ 2 +
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (P * D * KB) ^ 2 := hDeficit.2.2
  refine ⟨hPSD, ?_⟩
  rw [hTrace]
  exact completion_scalar_trace_bound
    (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (B * KB))
    (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (P * D * KB)) beta gamma Astar Rs mC
    (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg (B * KB))
    (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg (P * D * KB))
    (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg dB)
    (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg dC)
    hANonneg hmC hPairEnergy hFirstError hSecondError

end QuantumAlgorithm.OpenQuestions.MUB6
