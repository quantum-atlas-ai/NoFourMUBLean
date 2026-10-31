import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.CompletionComparisonPieces
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.CompletionJointErrorStack
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.CompletionPhaseDeficitBound
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open QuantumAlgorithm.Concepts.SketchSpectral.EvenSvtCore
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb
open QuantumAlgorithm.OpenQuestions.MultivarQsp.EncodingCore

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

namespace QuantumAlgorithm.OpenQuestions.MUB6

/-- The two actual comparison spans spend the joint three-block error energy.
The comparison parameter is arbitrary; all center frame certificates remain
explicit inputs. The joint lower-row term retains its exact `sqrt 6` bound. -/
theorem completion_two_span_square_bound
    (H : Matrix (Fin 6) (Fin 6) ℂ)
    (E0 : Matrix (Fin 2) (Fin 2) ℂ)
    (B0 : Matrix (Fin 2) (Fin 4) ℂ)
    (C0 : Matrix (Fin 4) (Fin 2) ℂ)
    (KB KC GB GC : Matrix (Fin 4) (Fin 2) ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (m A : ℝ)
    (hColumn : Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hRow : H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hKB : KBᴴ * KB = (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (hKC : KCᴴ * KC = (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (hKernel : B0 * KB = 0)
    (hInverse : B0 * GB = (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (hRange : GB * B0 = (1 : Matrix (Fin 4) (Fin 4) ℂ) - KB * KBᴴ)
    (hProjection : GC * C0ᴴ =
      (1 : Matrix (Fin 4) (Fin 4) ℂ) - KC * KCᴴ)
    (hm : 0 < m) (hA : 0 ≤ A)
    (hE0 : ‖E0‖ ≤ A) (hE : ‖completionBlockE H‖ ≤ A)
    (hGB : ‖GB‖ ≤ 1 / m) (hGC : ‖GC‖ ≤ 1 / m) :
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
    let Dcomparison := -(C0 * E0ᴴ * GBᴴ) +
      (Real.sqrt 6 : ℝ) • (KC * U * KBᴴ)
    let Z := Dactual - Dcomparison
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Z * PB) ^ 2 +
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (PC * Z * PK) ^ 2 ≤
        ((Real.sqrt 6 + A) / m) ^ 2 *
          (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dE ^ 2 +
            QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dB ^ 2 +
            QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dC ^ 2) := by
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
  let Dcomparison := -(C0 * E0ᴴ * GBᴴ) +
    (Real.sqrt 6 : ℝ) • (KC * U * KBᴴ)
  let Z := Dactual - Dcomparison
  let e := QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dE
  let beta := QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dB
  let gamma := QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dC
  let r := Real.sqrt (e ^ 2 + beta ^ 2)
  let t := Real.sqrt (6 : ℝ)
  let J := C * dEᴴ + Dactual * dBᴴ
  let NB := -(dC * E0ᴴ) - C * dEᴴ - Dactual * dBᴴ
  let NC := -(Eᴴ * dB) - dCᴴ * Dactual
  change QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Z * PB) ^ 2 +
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (PC * Z * PK) ^ 2 ≤
      ((t + A) / m) ^ 2 * (e ^ 2 + beta ^ 2 + gamma ^ 2)
  have ht : 0 ≤ t := Real.sqrt_nonneg 6
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hb : 0 ≤ beta := QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg dB
  have hc : 0 ≤ gamma := QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg dC
  have hR : r ^ 2 = e ^ 2 + beta ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg e) (sq_nonneg beta))
  have hbR : beta ≤ r :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg e])
  have hKBNorm : ‖KB‖ ≤ 1 := QuantumAlgorithm.OpenQuestions.MultivarQsp.EncodingCore.isometry_norm_le hKB
  have hKBAdjNorm : ‖KBᴴ‖ ≤ 1 := by
    simpa only [Matrix.l2_opNorm_conjTranspose] using hKBNorm
  have hPK : ‖PK‖ ≤ 1 := by
    calc
      _ ≤ ‖KB‖ * ‖KBᴴ‖ := Matrix.l2_opNorm_mul KB KBᴴ
      _ ≤ 1 * 1 := mul_le_mul hKBNorm hKBAdjNorm (norm_nonneg KBᴴ) zero_le_one
      _ = 1 := one_mul 1
  have hGBAdjNorm : ‖GBᴴ‖ ≤ 1 / m := by
    simpa only [Matrix.l2_opNorm_conjTranspose] using hGB
  have hD : ‖Dactual‖ ≤ t := completion_block_operator_bound H hColumn hRow
  have hPieces := completion_comparison_piece_identities H E0 B0 C0
    KB KC GB GC U hColumn hRow hKB hKC hKernel hInverse hRange hProjection
  have hBPiece : Z * PB = NB * GBᴴ := hPieces.1
  have hCPiece : PC * Z * PK = GC * NC * PK := hPieces.2.1
  have hJoint : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius J ≤ t * r :=
    (completion_joint_error_stack_bound H dE dB hRow).2.2
  have hSmall : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (dC * E0ᴴ) ≤ A * gamma := by
    calc
      _ ≤ QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius dC * ‖E0ᴴ‖ :=
        (frobenius_operator_mul_bounds dC E0ᴴ).2
      _ = gamma * ‖E0‖ := by rw [Matrix.l2_opNorm_conjTranspose]
      _ ≤ gamma * A := mul_le_mul_of_nonneg_left hE0 hc
      _ = A * gamma := mul_comm _ _
  have hNBAlg : NB = -(dC * E0ᴴ) + -J := by
    dsimp only [NB, J]
    abel
  have hNB : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius NB ≤ t * r + A * gamma := by
    calc
      _ = QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (-(dC * E0ᴴ) + -J) :=
        congrArg QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius hNBAlg
      _ ≤ QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (-(dC * E0ᴴ)) +
          QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (-J) :=
        QuantumAlgorithm.Concepts.SketchSpectral.EvenSvtCore.frobenius_add_bound _ _
      _ = QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (dC * E0ᴴ) +
          QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius J := by
        rw [QuantumAlgorithm.Concepts.SketchSpectral.EvenSvtCore.frobenius_neg_eq,
          QuantumAlgorithm.Concepts.SketchSpectral.EvenSvtCore.frobenius_neg_eq]
      _ ≤ A * gamma + t * r := add_le_add hSmall hJoint
      _ = _ := add_comm _ _
  have hInvNonneg : 0 ≤ 1 / m := div_nonneg zero_le_one hm.le
  have hU : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Z * PB) ≤
      (t * r + A * gamma) / m := by
    rw [hBPiece]
    calc
      _ ≤ QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius NB * ‖GBᴴ‖ :=
        (frobenius_operator_mul_bounds NB GBᴴ).2
      _ ≤ QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius NB * (1 / m) :=
        mul_le_mul_of_nonneg_left hGBAdjNorm
          (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg NB)
      _ ≤ (t * r + A * gamma) * (1 / m) :=
        mul_le_mul_of_nonneg_right hNB hInvNonneg
      _ = _ := by ring
  have hNC : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius NC ≤ A * beta + t * gamma :=
    completion_cross_displacement_frobenius_bound E dB dC Dactual A hE hD
  have hV : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (PC * Z * PK) ≤
      (A * r + t * gamma) / m := by
    rw [hCPiece]
    calc
      _ ≤ QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (GC * NC) * ‖PK‖ :=
        (frobenius_operator_mul_bounds (GC * NC) PK).2
      _ ≤ QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (GC * NC) * 1 :=
        mul_le_mul_of_nonneg_left hPK
          (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg (GC * NC))
      _ = QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (GC * NC) := mul_one _
      _ ≤ ‖GC‖ * QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius NC :=
        (frobenius_operator_mul_bounds GC NC).1
      _ ≤ (1 / m) * QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius NC :=
        mul_le_mul_of_nonneg_right hGC (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg NC)
      _ ≤ (1 / m) * (A * beta + t * gamma) :=
        mul_le_mul_of_nonneg_left hNC hInvNonneg
      _ ≤ (1 / m) * (A * r + t * gamma) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hbR hA) le_rfl) hInvNonneg
      _ = _ := by ring
  have hUB : 0 ≤ (t * r + A * gamma) / m :=
    div_nonneg (add_nonneg (mul_nonneg ht hr) (mul_nonneg hA hc)) hm.le
  have hVB : 0 ≤ (A * r + t * gamma) / m :=
    div_nonneg (add_nonneg (mul_nonneg hA hr) (mul_nonneg ht hc)) hm.le
  have hUSq : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (Z * PB) ^ 2 ≤
      ((t * r + A * gamma) / m) ^ 2 :=
    (sq_le_sq₀ (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg (Z * PB)) hUB).mpr hU
  have hVSq : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (PC * Z * PK) ^ 2 ≤
      ((A * r + t * gamma) / m) ^ 2 :=
    (sq_le_sq₀ (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg (PC * Z * PK)) hVB).mpr hV
  have hScalarIdentity :
      (t + A) ^ 2 * (r ^ 2 + gamma ^ 2) -
        ((t * r + A * gamma) ^ 2 + (A * r + t * gamma) ^ 2) =
          2 * t * A * (r - gamma) ^ 2 := by ring
  have hScalar : (t * r + A * gamma) ^ 2 + (A * r + t * gamma) ^ 2 ≤
      (t + A) ^ 2 * (r ^ 2 + gamma ^ 2) := by
    have hNonneg : 0 ≤ 2 * t * A * (r - gamma) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht) hA) (sq_nonneg _)
    linarith
  calc
    _ ≤ ((t * r + A * gamma) / m) ^ 2 +
        ((A * r + t * gamma) / m) ^ 2 := add_le_add hUSq hVSq
    _ = ((t * r + A * gamma) ^ 2 + (A * r + t * gamma) ^ 2) / m ^ 2 := by
      rw [div_pow, div_pow]
      ring
    _ ≤ ((t + A) ^ 2 * (r ^ 2 + gamma ^ 2)) / m ^ 2 :=
      div_le_div_of_nonneg_right hScalar (sq_nonneg m)
    _ = ((t + A) / m) ^ 2 * (e ^ 2 + beta ^ 2 + gamma ^ 2) := by
      rw [div_pow, hR]
      ring

end QuantumAlgorithm.OpenQuestions.MUB6
