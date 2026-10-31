import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.CompletionComparisonPieces
import QatlasOpenQuestionTests.MUB6CompletionFixture
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb

set_option autoImplicit false
set_option warningAsError true
open scoped Matrix BigOperators
open QuantumAlgorithm.OpenQuestions.MUB6
namespace QuantumAlgorithm.Tests.MUB6ComparisonPiecesRegression
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four

example : ∀ (H : Matrix (Fin 6) (Fin 6) ℂ)
  (E0 : Matrix (Fin 2) (Fin 2) ℂ)
  (B0 : Matrix (Fin 2) (Fin 4) ℂ)
  (C0 : Matrix (Fin 4) (Fin 2) ℂ)
  (KB KC GB GC : Matrix (Fin 4) (Fin 2) ℂ)
  (U : Matrix (Fin 2) (Fin 2) ℂ),
  Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) →
  H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) →
  KBᴴ * KB = (1 : Matrix (Fin 2) (Fin 2) ℂ) →
  KCᴴ * KC = (1 : Matrix (Fin 2) (Fin 2) ℂ) →
  B0 * KB = 0 →
  B0 * GB = (1 : Matrix (Fin 2) (Fin 2) ℂ) →
  GB * B0 = (1 : Matrix (Fin 4) (Fin 4) ℂ) - KB * KBᴴ →
  GC * C0ᴴ = (1 : Matrix (Fin 4) (Fin 4) ℂ) - KC * KCᴴ →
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
      (((1 : Matrix (Fin 4) (Fin 4) ℂ) - PC) * Z * PK) ^ 2 := @completion_comparison_piece_identities

def J0 : Matrix (Fin 4) (Fin 2) ℂ :=
  !![1, 0; 0, 1; 0, 0; 0, 0]
def J2 : Matrix (Fin 4) (Fin 2) ℂ :=
  !![0, 0; 0, 0; 1, 0; 0, 1]

theorem J0_gram : J0ᴴ * J0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [J0, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four]
theorem J2_gram : J2ᴴ * J2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [J2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four]
theorem J0_J2 : J0ᴴ * J2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [J0, J2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four]
theorem J0_complement : J0 * J0ᴴ = (1 : Matrix (Fin 4) (Fin 4) ℂ) - J2 * J2ᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  all_goals norm_num [J0, J2, Matrix.one_apply, Fin.ext_iff]
theorem J2_complement : J2 * J2ᴴ = (1 : Matrix (Fin 4) (Fin 4) ℂ) - J0 * J0ᴴ := by
  rw [J0_complement]
  abel

/-- Actual nonreal whole Gram, different centers, independent frame/inverse
certificates, and the legal zero comparison parameter consume every output. -/
example :
  let H := QuantumAlgorithm.Tests.MUB6CompletionFixture.H
  let E0 : Matrix (Fin 2) (Fin 2) ℂ := 1
  let B0 := J0ᴴ
  let C0 := J2
  let KB := J2
  let KC := J0
  let GB := J0
  let GC := J2
  let U : Matrix (Fin 2) (Fin 2) ℂ := 0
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
  exact completion_comparison_piece_identities QuantumAlgorithm.Tests.MUB6CompletionFixture.H 1 J0ᴴ J2 J2 J0 J0 J2 0
    QuantumAlgorithm.Tests.MUB6CompletionFixture.H_column_gram QuantumAlgorithm.Tests.MUB6CompletionFixture.H_row_gram J2_gram J0_gram J0_J2
    J0_gram J0_complement J2_complement

noncomputable def Z : Matrix (Fin 4) (Fin 4) ℂ :=
  completionBlockD QuantumAlgorithm.Tests.MUB6CompletionFixture.H + J2 * J0ᴴ
noncomputable def PB : Matrix (Fin 4) (Fin 4) ℂ := 1 - J2 * J2ᴴ
noncomputable def PC : Matrix (Fin 4) (Fin 4) ℂ := 1 - J0 * J0ᴴ
noncomputable def PK : Matrix (Fin 4) (Fin 4) ℂ := J2 * J2ᴴ

/-- All three actual pieces have a nonzero entry in this same fixture. -/
theorem three_piece_entries : (Z * PB) 0 0 = QuantumAlgorithm.Tests.MUB6CompletionFixture.omega ∧
    (PC * Z * PK) 2 2 = -QuantumAlgorithm.Tests.MUB6CompletionFixture.omega ∧
    (((1 : Matrix (Fin 4) (Fin 4) ℂ) - PC) * Z * PK) 0 2 =
      QuantumAlgorithm.Tests.MUB6CompletionFixture.omega := by
  dsimp only [Z, PB, PC, PK]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sub_apply,
    Matrix.add_apply, Fin.sum_univ_four, Fin.sum_univ_two]
  norm_num [J0, J2, completionBlockD, QuantumAlgorithm.Tests.MUB6CompletionFixture.H,
    Matrix.one_apply, Fin.ext_iff]
  exact ⟨rfl, rfl, rfl⟩


example : Z * PB ≠ 0 ∧ PC * Z * PK ≠ 0 ∧
    ((1 : Matrix (Fin 4) (Fin 4) ℂ) - PC) * Z * PK ≠ 0 := by
  have hw : QuantumAlgorithm.Tests.MUB6CompletionFixture.omega ≠ 0 := by
    intro he
    have h := QuantumAlgorithm.Tests.MUB6CompletionFixture.omega_normSq
    rw [he] at h
    norm_num at h
  refine ⟨?_, ?_, ?_⟩
  · intro he
    exact hw (three_piece_entries.1.symm.trans
      (congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 0) he))
  · intro he
    exact hw (neg_eq_zero.mp (three_piece_entries.2.1.symm.trans
      (congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 2 2) he)))
  · intro he
    exact hw (three_piece_entries.2.2.symm.trans
      (congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 2) he))

theorem seed_B_adjoint_C : seedBlockB QuantumAlgorithm.Tests.MUB6CompletionFixture.c = (seedBlockC QuantumAlgorithm.Tests.MUB6CompletionFixture.c)ᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [seedBlockB, seedBlockC, QuantumAlgorithm.Tests.MUB6CompletionFixture.c, Matrix.conjTranspose_apply]

theorem seed_inverse : seedBlockB QuantumAlgorithm.Tests.MUB6CompletionFixture.c * QuantumAlgorithm.Tests.MUB6CompletionFixture.GC = 1 := by
  rw [seed_B_adjoint_C]
  change QuantumAlgorithm.Tests.MUB6CompletionFixture.C0ᴴ * ((1 / 4 : ℝ) • QuantumAlgorithm.Tests.MUB6CompletionFixture.C0) = 1
  rw [Matrix.mul_smul, QuantumAlgorithm.Tests.MUB6CompletionFixture.C0_gram, smul_smul]
  norm_num

/-- Equal actual centers make both span pieces vanish for every parameter,
including nonunitary parameters; the kernel piece retains the actual Y. -/
theorem zero_center_pieces (U : Matrix (Fin 2) (Fin 2) ℂ) :
    let KB := QuantumAlgorithm.Tests.MUB6CompletionFixture.KC
    let KC := QuantumAlgorithm.Tests.MUB6CompletionFixture.KC
    let PK := KB * KBᴴ
    let PB := (1 : Matrix (Fin 4) (Fin 4) ℂ) - PK
    let PC := (1 : Matrix (Fin 4) (Fin 4) ℂ) - KC * KCᴴ
    let Dspan := -(seedBlockC QuantumAlgorithm.Tests.MUB6CompletionFixture.c * (seedBlockE (-1))ᴴ * QuantumAlgorithm.Tests.MUB6CompletionFixture.GCᴴ)
    let Dker := (Real.sqrt 6 : ℝ) • (KC * U * KBᴴ)
    let Z0 := completionBlockD QuantumAlgorithm.Tests.MUB6CompletionFixture.H - (Dspan + Dker)
    let Y := KCᴴ * completionBlockD QuantumAlgorithm.Tests.MUB6CompletionFixture.H * KB
    Z0 * PB = 0 ∧ PC * Z0 * PK = 0 ∧
      (1 - PC) * Z0 * PK = KC * (Y - (Real.sqrt 6 : ℝ) • U) * KBᴴ := by
  have hRange : QuantumAlgorithm.Tests.MUB6CompletionFixture.GC * seedBlockB QuantumAlgorithm.Tests.MUB6CompletionFixture.c =
      (1 : Matrix (Fin 4) (Fin 4) ℂ) - QuantumAlgorithm.Tests.MUB6CompletionFixture.KC * QuantumAlgorithm.Tests.MUB6CompletionFixture.KCᴴ := by
    rw [seed_B_adjoint_C]
    exact QuantumAlgorithm.Tests.MUB6CompletionFixture.GC_projection
  have h := completion_comparison_piece_identities QuantumAlgorithm.Tests.MUB6CompletionFixture.H (seedBlockE (-1))
    (seedBlockB QuantumAlgorithm.Tests.MUB6CompletionFixture.c) (seedBlockC QuantumAlgorithm.Tests.MUB6CompletionFixture.c)
    QuantumAlgorithm.Tests.MUB6CompletionFixture.KC QuantumAlgorithm.Tests.MUB6CompletionFixture.KC QuantumAlgorithm.Tests.MUB6CompletionFixture.GC QuantumAlgorithm.Tests.MUB6CompletionFixture.GC U
    QuantumAlgorithm.Tests.MUB6CompletionFixture.H_column_gram QuantumAlgorithm.Tests.MUB6CompletionFixture.H_row_gram QuantumAlgorithm.Tests.MUB6CompletionFixture.KC_gram QuantumAlgorithm.Tests.MUB6CompletionFixture.KC_gram
    QuantumAlgorithm.Tests.MUB6CompletionFixture.KC_kernel seed_inverse hRange QuantumAlgorithm.Tests.MUB6CompletionFixture.GC_projection
  dsimp only at h
  rw [QuantumAlgorithm.Tests.MUB6CompletionFixture.E_block, QuantumAlgorithm.Tests.MUB6CompletionFixture.B_block, QuantumAlgorithm.Tests.MUB6CompletionFixture.C_block] at h
  simp only [sub_self, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero,
    neg_zero] at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Explicitly consume the zero-displacement theorem with nonunitary 2I. -/
example :
    let U : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℝ) • 1

    let KB := QuantumAlgorithm.Tests.MUB6CompletionFixture.KC
    let KC := QuantumAlgorithm.Tests.MUB6CompletionFixture.KC
    let PK := KB * KBᴴ
    let PB := (1 : Matrix (Fin 4) (Fin 4) ℂ) - PK
    let PC := (1 : Matrix (Fin 4) (Fin 4) ℂ) - KC * KCᴴ
    let Dspan := -(seedBlockC QuantumAlgorithm.Tests.MUB6CompletionFixture.c * (seedBlockE (-1))ᴴ * QuantumAlgorithm.Tests.MUB6CompletionFixture.GCᴴ)
    let Dker := (Real.sqrt 6 : ℝ) • (KC * U * KBᴴ)
    let Z0 := completionBlockD QuantumAlgorithm.Tests.MUB6CompletionFixture.H - (Dspan + Dker)
    let Y := KCᴴ * completionBlockD QuantumAlgorithm.Tests.MUB6CompletionFixture.H * KB
    Z0 * PB = 0 ∧ PC * Z0 * PK = 0 ∧
      (1 - PC) * Z0 * PK = KC * (Y - (Real.sqrt 6 : ℝ) • U) * KBᴴ := zero_center_pieces ((2 : ℝ) • 1)

/-- The permitted parameter 2I really is nonunitary. -/
example : (((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ *
    ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) ≠ 1 := by
  intro he
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) he
  norm_num [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_apply, Complex.real_smul] at h00

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.completion_comparison_piece_identities
end QuantumAlgorithm.Tests.MUB6ComparisonPiecesRegression
