import QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.OrderedSpectralPerturbation.OrderedSpectralPerturbation
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.NoncommRing
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb

set_option autoImplicit false

open scoped Matrix ComplexOrder

namespace QuantumAlgorithm.OpenQuestions.MUB6

/-- Compressing the exact completion block Gram identity gives a positive
deficit whose trace is exactly the sum of two squared Frobenius errors.
The complementary projection is derived from the orthonormal frame. -/
theorem completion_deficit_gram
    (B : Matrix (Fin 2) (Fin 4) ℂ) (D : Matrix (Fin 4) (Fin 4) ℂ)
    (KB KC : Matrix (Fin 4) (Fin 2) ℂ)
    (hKB : KBᴴ * KB = 1) (hKC : KCᴴ * KC = 1)
    (hBlocks : Bᴴ * B + Dᴴ * D =
      (6 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) :
    let Y := KCᴴ * D * KB
    let P := (1 : Matrix (Fin 4) (Fin 4) ℂ) - KC * KCᴴ
    (6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Yᴴ * Y =
        (B * KB)ᴴ * (B * KB) + (P * D * KB)ᴴ * (P * D * KB) ∧
    ((6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Yᴴ * Y).PosSemidef ∧
    ((6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Yᴴ * Y).trace.re =
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (B * KB) ^ 2 +
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (P * D * KB) ^ 2 := by
  let Y : Matrix (Fin 2) (Fin 2) ℂ := KCᴴ * D * KB
  let P : Matrix (Fin 4) (Fin 4) ℂ := 1 - KC * KCᴴ
  change (6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Yᴴ * Y =
      (B * KB)ᴴ * (B * KB) + (P * D * KB)ᴴ * (P * D * KB) ∧
    ((6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Yᴴ * Y).PosSemidef ∧
    ((6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Yᴴ * Y).trace.re =
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (B * KB) ^ 2 +
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (P * D * KB) ^ 2
  have hQsq : (KC * KCᴴ) * (KC * KCᴴ) = KC * KCᴴ := by
    calc
      _ = KC * (KCᴴ * KC) * KCᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hKC, Matrix.mul_one]
  have hPH : Pᴴ = P := by
    simp only [P, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hPsq : P * P = P := by
    dsimp only [P]
    calc
      _ = 1 - KC * KCᴴ - KC * KCᴴ + (KC * KCᴴ) * (KC * KCᴴ) := by
        noncomm_ring
      _ = _ := by rw [hQsq]; noncomm_ring
  have hPGram : Pᴴ * P = P := by rw [hPH, hPsq]
  have hYGram : Yᴴ * Y = KBᴴ * Dᴴ * (KC * KCᴴ) * D * KB := by
    dsimp only [Y]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  have hProjected : (P * D * KB)ᴴ * (P * D * KB) =
      KBᴴ * Dᴴ * D * KB - Yᴴ * Y := by
    calc
      _ = KBᴴ * Dᴴ * (Pᴴ * P) * D * KB := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = KBᴴ * Dᴴ * P * D * KB := by rw [hPGram]
      _ = KBᴴ * Dᴴ * D * KB - KBᴴ * Dᴴ * (KC * KCᴴ) * D * KB := by
        dsimp only [P]
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.sub_mul]
      _ = _ := by rw [hYGram]
  have hCompressed : (B * KB)ᴴ * (B * KB) + KBᴴ * Dᴴ * D * KB =
      (6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    calc
      _ = KBᴴ * (Bᴴ * B + Dᴴ * D) * KB := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hBlocks, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hKB]
  have hDeficit : (6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Yᴴ * Y =
      (B * KB)ᴴ * (B * KB) + (P * D * KB)ᴴ * (P * D * KB) := by
    rw [hProjected, ← hCompressed]
    noncomm_ring
  refine ⟨hDeficit, ?_, ?_⟩
  · rw [hDeficit]
    exact (Matrix.posSemidef_conjTranspose_mul_self (B * KB)).add
      (Matrix.posSemidef_conjTranspose_mul_self (P * D * KB))
  · calc
      _ = ((B * KB)ᴴ * (B * KB)).trace.re +
          ((P * D * KB)ᴴ * (P * D * KB)).trace.re := by
        rw [hDeficit, Matrix.trace_add, Complex.add_re]
      _ = _ := congrArg₂ (fun x y : ℝ => x + y)
        (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq_trace (B * KB)).symm
        (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq_trace (P * D * KB)).symm

end QuantumAlgorithm.OpenQuestions.MUB6
