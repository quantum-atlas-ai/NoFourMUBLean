import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.ComparisonProjectionPythagoras
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.CompletionBlockGrams
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.ProjectedCompletionIdentity
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Abel
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb

set_option autoImplicit false

open scoped Matrix

namespace QuantumAlgorithm.OpenQuestions.MUB6

private theorem completion_frame_complement_properties
    (K : Matrix (Fin 4) (Fin 2) ℂ)
    (hK : Kᴴ * K = (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    ((1 : Matrix (Fin 4) (Fin 4) ℂ) - K * Kᴴ)ᴴ = 1 - K * Kᴴ ∧
      (1 - K * Kᴴ) * (1 - K * Kᴴ) = 1 - K * Kᴴ := by
  have hProj : (K * Kᴴ) * (K * Kᴴ) = K * Kᴴ := by
    calc
      _ = K * (Kᴴ * K) * Kᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hK, Matrix.mul_one]
  constructor
  · simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · calc
      _ = 1 - K * Kᴴ - K * Kᴴ + (K * Kᴴ) * (K * Kᴴ) := by noncomm_ring
      _ = _ := by rw [hProj]; noncomm_ring

/-- Actual whole-matrix Gram equations and certified center frames give the
three comparison pieces and their exact Frobenius square decomposition.
The comparison parameter U is an arbitrary complex matrix. -/
theorem completion_comparison_piece_identities
    (H : Matrix (Fin 6) (Fin 6) ℂ)
    (E0 : Matrix (Fin 2) (Fin 2) ℂ)
    (B0 : Matrix (Fin 2) (Fin 4) ℂ)
    (C0 : Matrix (Fin 4) (Fin 2) ℂ)
    (KB KC GB GC : Matrix (Fin 4) (Fin 2) ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hColumn : Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hRow : H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hKB : KBᴴ * KB = (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (hKC : KCᴴ * KC = (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (hKernel : B0 * KB = 0)
    (hInverse : B0 * GB = (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (hRange : GB * B0 = (1 : Matrix (Fin 4) (Fin 4) ℂ) - KB * KBᴴ)
    (hProjection : GC * C0ᴴ =
      (1 : Matrix (Fin 4) (Fin 4) ℂ) - KC * KCᴴ) :
    let E := completionBlockE H
    let B := completionBlockB H
    let C := completionBlockC H
    let Dactual := completionBlockD H
    let dE := E - E0
    let dB := B - B0
    let dC := C - C0
    let PK := KB * KBᴴ
    let PB := (1 : Matrix (Fin 4) (Fin 4) ℂ) - PK
    let PC := (1 : Matrix (Fin 4) (Fin 4) ℂ) - KC * KCᴴ
    let Dspan := -(C0 * E0ᴴ * GBᴴ)
    let Dker := (Real.sqrt 6 : ℝ) • (KC * U * KBᴴ)
    let Dcomparison := Dspan + Dker
    let Z := Dactual - Dcomparison
    let Y := KCᴴ * Dactual * KB
    Z * PB = (-(dC * E0ᴴ) - C * dEᴴ - Dactual * dBᴴ) * GBᴴ ∧
      PC * Z * PK = GC * (-(Eᴴ * dB) - dCᴴ * Dactual) * PK ∧
      ((1 : Matrix (Fin 4) (Fin 4) ℂ) - PC) * Z * PK =
        KC * (Y - (Real.sqrt 6 : ℝ) • U) * KBᴴ ∧
      Z = Z * PB + PC * Z * PK +
        ((1 : Matrix (Fin 4) (Fin 4) ℂ) - PC) * Z * PK ∧
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius Z ^ 2 =
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Z * PB) ^ 2 +
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (PC * Z * PK) ^ 2 +
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
          (((1 : Matrix (Fin 4) (Fin 4) ℂ) - PC) * Z * PK) ^ 2 := by
  let E := completionBlockE H
  let B := completionBlockB H
  let C := completionBlockC H
  let Dactual := completionBlockD H
  let dE := E - E0
  let dB := B - B0
  let dC := C - C0
  let PK : Matrix (Fin 4) (Fin 4) ℂ := KB * KBᴴ
  let PB : Matrix (Fin 4) (Fin 4) ℂ := 1 - PK
  let PC : Matrix (Fin 4) (Fin 4) ℂ := 1 - KC * KCᴴ
  let Dspan := -(C0 * E0ᴴ * GBᴴ)
  let Dker := (Real.sqrt 6 : ℝ) • (KC * U * KBᴴ)
  let Dcomparison := Dspan + Dker
  let Z := Dactual - Dcomparison
  let Y := KCᴴ * Dactual * KB
  let W := -(Eᴴ * dB) - dCᴴ * Dactual
  change Z * PB = (-(dC * E0ᴴ) - C * dEᴴ - Dactual * dBᴴ) * GBᴴ ∧
    PC * Z * PK = GC * W * PK ∧
    (1 - PC) * Z * PK = KC * (Y - (Real.sqrt 6 : ℝ) • U) * KBᴴ ∧
    Z = Z * PB + PC * Z * PK + (1 - PC) * Z * PK ∧
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius Z ^ 2 =
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Z * PB) ^ 2 +
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (PC * Z * PK) ^ 2 +
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius ((1 - PC) * Z * PK) ^ 2
  have hPBProps : PBᴴ = PB ∧ PB * PB = PB :=
    completion_frame_complement_properties KB hKB
  have hPCProps : PCᴴ = PC ∧ PC * PC = PC :=
    completion_frame_complement_properties KC hKC
  have hComplement : (1 : Matrix (Fin 4) (Fin 4) ℂ) - PB = PK := by
    dsimp only [PB]
    abel
  have hGBRange : GB * B0 = PB := hRange
  have hPBGB : PB * GB = GB := by
    rw [← hGBRange, Matrix.mul_assoc, hInverse, Matrix.mul_one]
  have hGBPB : GBᴴ * PB = GBᴴ := by
    have he := congrArg (fun M : Matrix (Fin 4) (Fin 2) ℂ => Mᴴ) hPBGB
    simpa only [Matrix.conjTranspose_mul, hPBProps.1] using he
  have hPBAdj : PB = B0ᴴ * GBᴴ := by
    have he := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => Mᴴ) hGBRange
    simpa only [Matrix.conjTranspose_mul, hPBProps.1] using he.symm
  have hKBleftPB : KBᴴ * PB = 0 := by
    dsimp only [PB, PK]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      hKB, Matrix.one_mul, sub_self]
  have hKBleftPK : KBᴴ * PK = KBᴴ := by
    dsimp only [PK]
    rw [← Matrix.mul_assoc, hKB, Matrix.one_mul]
  have hPCkc : PC * KC = 0 := by
    dsimp only [PC]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
      hKC, Matrix.mul_one, sub_self]
  have hSpanPB : Dspan * PB = Dspan := by
    dsimp only [Dspan]
    rw [Matrix.neg_mul, Matrix.mul_assoc, hGBPB]
  have hSpanPK : Dspan * PK = 0 := by
    rw [← hComplement, Matrix.mul_sub, Matrix.mul_one, hSpanPB, sub_self]
  have hKerPB : Dker * PB = 0 := by
    dsimp only [Dker]
    rw [Matrix.smul_mul, Matrix.mul_assoc, hKBleftPB, Matrix.mul_zero, smul_zero]
  have hKerPK : Dker * PK = Dker := by
    dsimp only [Dker]
    rw [Matrix.smul_mul, Matrix.mul_assoc, hKBleftPK]
  have hPCker : PC * Dker = 0 := by
    dsimp only [Dker]
    rw [Matrix.mul_smul]
    simp only [← Matrix.mul_assoc, hPCkc, Matrix.zero_mul, smul_zero]
  have hZPB : Z * PB = Dactual * PB - Dspan := by
    dsimp only [Z, Dcomparison]
    rw [Matrix.sub_mul, Matrix.add_mul, hSpanPB, hKerPB, add_zero]
  have hZPK : Z * PK = Dactual * PK - Dker := by
    dsimp only [Z, Dcomparison]
    rw [Matrix.sub_mul, Matrix.add_mul, hSpanPK, hKerPK, zero_add]
  have hCross : Dactual * Bᴴ = -(C * Eᴴ) :=
    (completion_actual_block_grams H hColumn hRow).2.2.2.2.1
  have hDB0 : Dactual * B0ᴴ = -(C * Eᴴ) - Dactual * dBᴴ := by
    dsimp only [dB]
    simp only [Matrix.conjTranspose_sub, Matrix.mul_sub]
    rw [hCross]
    abel
  have hBCore : -(C * Eᴴ) - Dactual * dBᴴ + C0 * E0ᴴ =
      -(dC * E0ᴴ) - C * dEᴴ - Dactual * dBᴴ := by
    dsimp only [dC, dE]
    simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  have hBPiece : Z * PB =
      (-(dC * E0ᴴ) - C * dEᴴ - Dactual * dBᴴ) * GBᴴ := by
    calc
      _ = Dactual * PB - Dspan := hZPB
      _ = (Dactual * B0ᴴ) * GBᴴ + (C0 * E0ᴴ) * GBᴴ := by
        rw [hPBAdj, ← Matrix.mul_assoc]
        dsimp only [Dspan]
        rw [sub_neg_eq_add]
      _ = (Dactual * B0ᴴ + C0 * E0ᴴ) * GBᴴ := by rw [Matrix.add_mul]
      _ = _ := by rw [hDB0, hBCore]
  have hProjected : PC * Dactual * KB = GC * W * KB :=
    completion_center_projected_identity H B0 C0 KB KC GC
      hColumn hRow hKernel hProjection
  have hCBase : PC * Z * PK = PC * Dactual * PK := by
    rw [Matrix.mul_assoc, hZPK, Matrix.mul_sub, hPCker, sub_zero]
    simp only [Matrix.mul_assoc]
  have hCPiece : PC * Z * PK = GC * W * PK := by
    calc
      _ = PC * Dactual * PK := hCBase
      _ = (PC * Dactual * KB) * KBᴴ := by
        dsimp only [PK]
        simp only [Matrix.mul_assoc]
      _ = (GC * W * KB) * KBᴴ := by rw [hProjected]
      _ = GC * W * PK := by
        dsimp only [PK]
        simp only [Matrix.mul_assoc]
  have hLeftComplement : (1 : Matrix (Fin 4) (Fin 4) ℂ) - PC = KC * KCᴴ := by
    dsimp only [PC]
    abel
  have hCompressed : (1 - PC) * Dactual * PK = KC * Y * KBᴴ := by
    rw [hLeftComplement]
    dsimp only [Y, PK]
    simp only [Matrix.mul_assoc]
  have hLeftKer : (1 - PC) * Dker = Dker := by
    rw [Matrix.sub_mul, Matrix.one_mul, hPCker, sub_zero]
  have hKPiece : (1 - PC) * Z * PK =
      KC * (Y - (Real.sqrt 6 : ℝ) • U) * KBᴴ := by
    calc
      _ = (1 - PC) * (Z * PK) := Matrix.mul_assoc _ _ _
      _ = (1 - PC) * (Dactual * PK - Dker) := by rw [hZPK]
      _ = (1 - PC) * Dactual * PK - Dker := by
        rw [Matrix.mul_sub, hLeftKer]
        simp only [Matrix.mul_assoc]
      _ = KC * Y * KBᴴ - Dker := by rw [hCompressed]
      _ = _ := by
        dsimp only [Dker]
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hPyth := comparison_projection_pythagoras Z PB PC
    hPBProps.1 hPBProps.2 hPCProps.1 hPCProps.2
  have hSumSq :
      Z = Z * PB + PC * Z * PK + (1 - PC) * Z * PK ∧
        QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius Z ^ 2 =
          QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Z * PB) ^ 2 +
          QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (PC * Z * PK) ^ 2 +
          QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius ((1 - PC) * Z * PK) ^ 2 := by
    simpa only [hComplement] using hPyth
  exact ⟨hBPiece, hCPiece, hKPiece, hSumSq.1, hSumSq.2⟩

end QuantumAlgorithm.OpenQuestions.MUB6
