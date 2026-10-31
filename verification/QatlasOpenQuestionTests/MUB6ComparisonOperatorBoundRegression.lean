import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.CompletionComparisonOperatorBound
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Real.Sqrt
open QuantumAlgorithm.Foundations.ReferenceError.RefTraceError

set_option autoImplicit false
set_option warningAsError true

open scoped Matrix Matrix.Norms.L2Operator

namespace QuantumAlgorithm.Tests.MUB6ComparisonOperatorBoundRegression

open QuantumAlgorithm.OpenQuestions.MUB6

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four

/-! ## Independent non-real actual centers, frames, kernels and certificates -/

noncomputable def tE0 : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, 1]
noncomputable def tB0 : Matrix (Fin 2) (Fin 4) ℂ := !![1, 0, 1, 0; 0, 1, 0, Complex.I]
noncomputable def tC0 : Matrix (Fin 4) (Fin 2) ℂ := !![1, 0; 0, 1; 1, 0; 0, Complex.I]
noncomputable def tKB : Matrix (Fin 4) (Fin 2) ℂ :=
  ((Real.sqrt 2)⁻¹ : ℝ) • !![1, 0; 0, 1; -1, 0; 0, Complex.I]
noncomputable def tKC : Matrix (Fin 4) (Fin 2) ℂ :=
  ((Real.sqrt 2)⁻¹ : ℝ) • !![1, 0; 0, 1; -1, 0; 0, -Complex.I]
noncomputable def tGB : Matrix (Fin 4) (Fin 2) ℂ := tB0ᴴ * (tB0 * tB0ᴴ)⁻¹
noncomputable def tU : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![Complex.I, 1]
def tmB : ℝ := 1

private theorem inv_sqrt2_two : ((Real.sqrt 2)⁻¹ : ℝ) * ((Real.sqrt 2)⁻¹ * 2) = 1 := by
  have hne : (Real.sqrt 2 : ℝ) ≠ 0 := by
    intro hc
    have := Real.sqrt_eq_zero'.mp hc
    norm_num at this
  field_simp
  nlinarith [Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]

private theorem inv_sqrt2_sq : ((Real.sqrt 2)⁻¹ : ℝ) * ((Real.sqrt 2)⁻¹ : ℝ) * 2 = 1 := by
  rw [mul_assoc]
  exact inv_sqrt2_two

theorem tB0_row_gram :
    tB0 * tB0ᴴ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    norm_num [tB0, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply, Fin.sum_univ_succ, Complex.I_mul_I, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im]

theorem tB0KB : tB0 * tKB = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    norm_num [tB0, tKB, Matrix.mul_apply, Matrix.smul_apply, Matrix.zero_apply,
      Fin.sum_univ_succ, Complex.I_mul_I, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
      inv_sqrt2_two]

theorem tKB_gram : tKBᴴ * tKB = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hraw : ((!![1, 0; 0, 1; -1, 0; 0, Complex.I] : Matrix (Fin 4) (Fin 2) ℂ))ᴴ *
      (!![1, 0; 0, 1; -1, 0; 0, Complex.I] : Matrix (Fin 4) (Fin 2) ℂ) =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;>
      norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
        Matrix.one_apply, Fin.sum_univ_succ, Complex.I_mul_I, Complex.mul_re,
        Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im]
  dsimp only [tKB]
  simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hraw]
  rw [inv_sqrt2_two, one_smul]

theorem tC0KC : tC0ᴴ * tKC = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    norm_num [tC0, tKC, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.zero_apply, Fin.sum_univ_succ, Complex.I_mul_I,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im]

theorem tKC_gram : tKCᴴ * tKC = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hraw : ((!![1, 0; 0, 1; -1, 0; 0, -Complex.I] : Matrix (Fin 4) (Fin 2) ℂ))ᴴ *
      (!![1, 0; 0, 1; -1, 0; 0, -Complex.I] : Matrix (Fin 4) (Fin 2) ℂ) =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;>
      norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
        Matrix.one_apply, Fin.sum_univ_succ, Complex.I_mul_I, Complex.mul_re,
        Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im]
  dsimp only [tKC]
  simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hraw]
  rw [inv_sqrt2_two, one_smul]

theorem tU_mem : tU ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  refine (Matrix.mem_unitaryGroup_iff' (n := (Fin 2)) (α := ℂ)).mpr ?_
  show tUᴴ * tU = 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    norm_num [tU, Matrix.diagonal, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, Fin.sum_univ_succ, Complex.I_mul_I, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im]

theorem tGB_eq : tGB = tB0ᴴ * (tB0 * tB0ᴴ)⁻¹ := rfl

theorem tB0B0t_inv :
    (tB0 * tB0ᴴ)⁻¹ = (((2 : ℝ) : ℂ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [tB0_row_gram]
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
      Complex.real_smul, Complex.ofReal_ofNat]

theorem tGB_scale : tGB = (((2 : ℝ) : ℂ)⁻¹) • tB0ᴴ := by
  rw [tGB_eq, tB0B0t_inv, Matrix.mul_smul, Matrix.mul_one]

theorem tB0_norm_sq : ‖tB0‖ * ‖tB0‖ = 2 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (tB0ᴴ : Matrix (Fin 4) (Fin 2) ℂ)
  rw [Matrix.conjTranspose_conjTranspose] at h
  rw [Matrix.l2_opNorm_conjTranspose tB0] at h
  rw [tB0_row_gram] at h
  rw [norm_smul, QuantumAlgorithm.Foundations.ReferenceError.RefTraceError.l2_norm_one_eq, mul_one,
    Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  exact h.symm

theorem tGB_norm_sq : ‖tGB‖ * ‖tGB‖ = 1 / 2 := by
  rw [tGB_scale, norm_smul]
  have hconj : ‖tB0ᴴ‖ = ‖tB0‖ := Matrix.l2_opNorm_conjTranspose tB0
  rw [hconj]
  have hs : ‖(((2 : ℝ) : ℂ)⁻¹)‖ = (1 / 2 : ℝ) := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [hs]
  have hB : 0 ≤ ‖tB0‖ := norm_nonneg tB0
  nlinarith [tB0_norm_sq]

theorem tGB_norm_le : ‖tGB‖ ≤ 1 / tmB := by
  have hs : ‖tGB‖ ^ 2 ≤ 1 := by
    nlinarith [tGB_norm_sq]
  have : ‖tGB‖ ≤ 1 := by
    nlinarith [sq_nonneg (‖tGB‖ - 1), sq_nonneg (‖tGB‖ + 1), norm_nonneg tGB]
  simpa [tmB] using this

theorem tmB_pos : 0 < tmB := by norm_num [tmB]

/-- Full frozen main type, bound by `@`. -/
example : ∀ (E0 : Matrix (Fin 2) (Fin 2) ℂ)
  (B0 : Matrix (Fin 2) (Fin 4) ℂ)
  (C0 : Matrix (Fin 4) (Fin 2) ℂ)
  (KB KC GB : Matrix (Fin 4) (Fin 2) ℂ)
  (U : Matrix (Fin 2) (Fin 2) ℂ) (mB : ℝ),
  KBᴴ * KB = (1 : Matrix (Fin 2) (Fin 2) ℂ) →
  KCᴴ * KC = (1 : Matrix (Fin 2) (Fin 2) ℂ) →
  B0 * KB = 0 →
  C0ᴴ * KC = 0 →
  GB = B0ᴴ * (B0 * B0ᴴ)⁻¹ →
  U ∈ Matrix.unitaryGroup (Fin 2) ℂ →
  0 < mB →
  ‖GB‖ ≤ 1 / mB →
  let PK := KB * KBᴴ
  let Ds := -(C0 * E0ᴴ * GBᴴ)
  let Dk := (Real.sqrt 6 : ℝ) • (KC * U * KBᴴ)
  let D := Ds + Dk
  let R : Matrix (Fin 4) (Fin 6) ℂ :=
    (Matrix.fromCols C0 D).submatrix id
      (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6).symm
  ‖R‖ ≤ max (Real.sqrt 6)
      (‖C0‖ * Real.sqrt (1 + (‖E0‖ / mB) ^ 2)) ∧
  ‖D‖ ≤ max (Real.sqrt 6) (‖C0‖ * ‖E0‖ / mB) ∧
  ‖D * PK‖ = Real.sqrt 6 := @completion_comparison_operator_bounds

/-! ## Actual non-real call: all three outputs -/

private theorem nonreal_call :
    let PK := tKB * tKBᴴ
    let Ds := -(tC0 * tE0ᴴ * tGBᴴ)
    let Dk := (Real.sqrt 6 : ℝ) • (tKC * tU * tKBᴴ)
    let D := Ds + Dk
    let R : Matrix (Fin 4) (Fin 6) ℂ :=
      (Matrix.fromCols tC0 D).submatrix id
        (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6).symm
    ‖R‖ ≤ max (Real.sqrt 6)
        (‖tC0‖ * Real.sqrt (1 + (‖tE0‖ / tmB) ^ 2)) ∧
    ‖D‖ ≤ max (Real.sqrt 6) (‖tC0‖ * ‖tE0‖ / tmB) ∧
    ‖D * PK‖ = Real.sqrt 6 :=
  completion_comparison_operator_bounds tE0 tB0 tC0 tKB tKC tGB tU tmB
    tKB_gram tKC_gram tB0KB tC0KC tGB_eq tU_mem tmB_pos tGB_norm_le

/-- All three outputs on the independent non-real actual centers. -/
example :
    let PK := tKB * tKBᴴ
    let Ds := -(tC0 * tE0ᴴ * tGBᴴ)
    let Dk := (Real.sqrt 6 : ℝ) • (tKC * tU * tKBᴴ)
    let D := Ds + Dk
    let R : Matrix (Fin 4) (Fin 6) ℂ :=
      (Matrix.fromCols tC0 D).submatrix id
        (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6).symm
    (‖R‖ ≤ max (Real.sqrt 6)
        (‖tC0‖ * Real.sqrt (1 + (‖tE0‖ / tmB) ^ 2)) ∧
      ‖D‖ ≤ max (Real.sqrt 6) (‖tC0‖ * ‖tE0‖ / tmB) ∧
      ‖D * PK‖ = Real.sqrt 6) ∧
    D = Ds + Dk := ⟨nonreal_call, rfl⟩

/-! ## zeroE0: E0 = 0 keeps all three outputs (opE0 = 0) -/

private theorem zeroE0_call :
    let PK := tKB * tKBᴴ
    let Ds := -(tC0 * (0 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * tGBᴴ)
    let Dk := (Real.sqrt 6 : ℝ) • (tKC * tU * tKBᴴ)
    let D := Ds + Dk
    let R : Matrix (Fin 4) (Fin 6) ℂ :=
      (Matrix.fromCols tC0 D).submatrix id
        (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6).symm
    ‖R‖ ≤ max (Real.sqrt 6)
        (‖tC0‖ * Real.sqrt (1 + (‖(0 : Matrix (Fin 2) (Fin 2) ℂ)‖ / tmB) ^ 2)) ∧
    ‖D‖ ≤ max (Real.sqrt 6) (‖tC0‖ * ‖(0 : Matrix (Fin 2) (Fin 2) ℂ)‖ / tmB) ∧
    ‖D * PK‖ = Real.sqrt 6 :=
  completion_comparison_operator_bounds 0 tB0 tC0 tKB tKC tGB tU tmB
    tKB_gram tKC_gram tB0KB tC0KC tGB_eq tU_mem tmB_pos tGB_norm_le

/-- zeroE0: three outputs hold with `‖E0‖ = 0`. -/
example :
    let PK := tKB * tKBᴴ
    let Ds := -(tC0 * (0 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * tGBᴴ)
    let Dk := (Real.sqrt 6 : ℝ) • (tKC * tU * tKBᴴ)
    let D := Ds + Dk
    let R : Matrix (Fin 4) (Fin 6) ℂ :=
      (Matrix.fromCols tC0 D).submatrix id
        (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6).symm
    (‖R‖ ≤ max (Real.sqrt 6)
        (‖tC0‖ * Real.sqrt (1 + (‖(0 : Matrix (Fin 2) (Fin 2) ℂ)‖ / tmB) ^ 2)) ∧
      ‖D‖ ≤ max (Real.sqrt 6) (‖tC0‖ * ‖(0 : Matrix (Fin 2) (Fin 2) ℂ)‖ / tmB) ∧
      ‖D * PK‖ = Real.sqrt 6) :=
  zeroE0_call

/-- zeroSpan: with `E0 = 0`, `Ds = 0` and the bounds reduce to the
kernel `sqrt 6` constants. -/
example :
    let PK := tKB * tKBᴴ
    let Ds := -(tC0 * (0 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * tGBᴴ)
    let Dk := (Real.sqrt 6 : ℝ) • (tKC * tU * tKBᴴ)
    let D := Ds + Dk
    Ds = 0 ∧
      ‖D‖ ≤ max (Real.sqrt 6) (‖tC0‖ * ‖(0 : Matrix (Fin 2) (Fin 2) ℂ)‖ / tmB) ∧
      ‖D * PK‖ = Real.sqrt 6 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, neg_zero]
  · exact (zeroE0_call).2.1
  · exact (zeroE0_call).2.2

/-! ## Both pieces nonzero: mixed D = Ds + Dk and all three outputs -/

private noncomputable def mixedDs : Matrix (Fin 4) (Fin 4) ℂ := -(tC0 * tE0ᴴ * tGBᴴ)
private noncomputable def mixedDk : Matrix (Fin 4) (Fin 4) ℂ :=
  (Real.sqrt 6 : ℝ) • (tKC * tU * tKBᴴ)

theorem mixedDk_norm : ‖mixedDk‖ = Real.sqrt 6 := by
  have hKerNorm : ‖tKC * tU * tKBᴴ‖ = 1 := by
    have hgram : ((tKC * tU * tKBᴴ)ᴴ) * (tKC * tU * tKBᴴ) = tKB * tKBᴴ := by
      have h1 : ((tKC * tU * tKBᴴ)ᴴ) = tKB * tUᴴ * tKCᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      rw [h1]
      have h2 : (tKB * tUᴴ * tKCᴴ) * (tKC * tU * tKBᴴ) = tKB * (tUᴴ * tU) * tKBᴴ := by
        have hinner : tKCᴴ * (tKC * (tU * tKBᴴ)) = tU * tKBᴴ := by
          rw [← Matrix.mul_assoc, tKC_gram, Matrix.one_mul]
        simp only [Matrix.mul_assoc, hinner]
      rw [h2]
      have hU'U : tUᴴ * tU = 1 := by
        simpa only [Matrix.star_eq_conjTranspose] using
          (Matrix.mem_unitaryGroup_iff' (n := (Fin 2)) (α := ℂ)).mp tU_mem
      rw [hU'U, Matrix.mul_one]
    have hsq : ‖tKC * tU * tKBᴴ‖ * ‖tKC * tU * tKBᴴ‖ = 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self (tKC * tU * tKBᴴ), hgram]
      have hKBnorm : ‖tKB‖ = 1 := by
        have h := Matrix.l2_opNorm_conjTranspose_mul_self tKB
        rw [tKB_gram, QuantumAlgorithm.Foundations.ReferenceError.RefTraceError.l2_norm_one_eq] at h
        have hpow : ‖tKB‖ ^ 2 = 1 := by nlinarith
        rcases (sq_eq_one_iff (a := ‖tKB‖)).mp hpow with h | h
        · exact h
        · linarith [norm_nonneg tKB]
      have h : ‖tKB * tKBᴴ‖ = ‖tKB‖ * ‖tKB‖ := by
        have h2 := Matrix.l2_opNorm_conjTranspose_mul_self tKBᴴ
        rw [Matrix.conjTranspose_conjTranspose] at h2
        rw [Matrix.l2_opNorm_conjTranspose tKB] at h2
        exact h2
      rw [h, hKBnorm, one_mul]
    have hpow : ‖tKC * tU * tKBᴴ‖ ^ 2 = 1 := by nlinarith
    rcases (sq_eq_one_iff (a := ‖tKC * tU * tKBᴴ‖)).mp hpow with h | h
    · exact h
    · linarith [norm_nonneg (tKC * tU * tKBᴴ)]
  dsimp only [mixedDk]
  rw [norm_smul, hKerNorm, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg 6)]

theorem mixedDk_nonzero : mixedDk ≠ 0 := by
  intro h
  have h2 := mixedDk_norm
  rw [h, norm_zero] at h2
  have : (0:ℝ) < Real.sqrt 6 := Real.sqrt_pos_of_pos (by norm_num)
  linarith

theorem mixedDs_nonzero : mixedDs ≠ 0 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 0) h
  simp only [Matrix.zero_apply] at h00
  have he : mixedDs 0 0 = (((2 : ℝ) : ℂ)⁻¹) * Complex.I := by
    simp only [mixedDs, tGB_scale, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_smul,
      Matrix.neg_apply, Matrix.mul_apply, tC0, tE0, tB0, Matrix.smul_apply,
      Fin.sum_univ_succ, Matrix.conjTranspose_apply]
    norm_num [Complex.I_mul_I, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im]
  rw [he] at h00
  norm_num at h00

/-- Both comparison pieces are nonzero, and the mixed `D = Ds + Dk`
retains all three source outputs. -/
example :
    let PK := tKB * tKBᴴ
    let D := mixedDs + mixedDk
    let R : Matrix (Fin 4) (Fin 6) ℂ :=
      (Matrix.fromCols tC0 D).submatrix id
        (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6).symm
    mixedDs ≠ 0 ∧ mixedDk ≠ 0 ∧
      D = mixedDs + mixedDk ∧
      ‖R‖ ≤ max (Real.sqrt 6)
        (‖tC0‖ * Real.sqrt (1 + (‖tE0‖ / tmB) ^ 2)) ∧
      ‖D‖ ≤ max (Real.sqrt 6) (‖tC0‖ * ‖tE0‖ / tmB) ∧
      ‖D * PK‖ = Real.sqrt 6 := by
  refine ⟨mixedDs_nonzero, mixedDk_nonzero, rfl, ?_, ?_, ?_⟩
  · exact (nonreal_call).1
  · exact (nonreal_call).2.1
  · exact (nonreal_call).2.2

/-! ## Unitary premise boundary -/

/-- The zero matrix is not unitary; the premise fails and is not faked. -/
example : ¬ ((0 : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ) := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0)
    ((Matrix.mem_unitaryGroup_iff (n := (Fin 2)) (α := ℂ)).mp h)
  norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply,
    Matrix.one_apply, Fin.sum_univ_succ, star_zero] at h00

/-- Non-unitary `2I` fails the premise. -/
example :
    ¬ (((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∈
        Matrix.unitaryGroup (Fin 2) ℂ) := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0)
    ((Matrix.mem_unitaryGroup_iff (n := (Fin 2)) (α := ℂ)).mp h)
  norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.one_apply, Fin.sum_univ_succ, Complex.real_smul] at h00

/-- An actual `unitaryGroup` member does call the main theorem. -/
example :
    let PK := tKB * tKBᴴ
    let D := -(tC0 * tE0ᴴ * tGBᴴ) + (Real.sqrt 6 : ℝ) • (tKC * tU * tKBᴴ)
    ‖D * PK‖ = Real.sqrt 6 :=
  (completion_comparison_operator_bounds tE0 tB0 tC0 tKB tKC tGB tU tmB
    tKB_gram tKC_gram tB0KB tC0KC tGB_eq tU_mem tmB_pos tGB_norm_le).2.2

/-! ## Actual R column order: first 2 / last 4 -/

/-- `R` is the actual Fin6 rowblock in first-2 / last-4 `finSumFinEquiv.symm`
order: the first two columns are `C0` and the last four are `D`. -/
example :
    let D := -(tC0 * tE0ᴴ * tGBᴴ) + (Real.sqrt 6 : ℝ) • (tKC * tU * tKBᴴ)
    let R : Matrix (Fin 4) (Fin 6) ℂ :=
      (Matrix.fromCols tC0 D).submatrix id
        (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6).symm
    (∀ (i : Fin 4) (j : Fin 2), R i (Fin.castAdd 4 j) = tC0 i j) ∧
    (∀ (i : Fin 4) (k : Fin 4), R i (Fin.natAdd 2 k) = D i k) := by
  dsimp only
  refine ⟨fun i j => ?_, fun i k => ?_⟩
  · rw [Matrix.submatrix_apply, id_eq, finSumFinEquiv_symm_apply_castAdd]
    rfl
  · rw [Matrix.submatrix_apply, id_eq, finSumFinEquiv_symm_apply_natAdd]
    rfl

/-- The exact `‖D * PK‖ = sqrt 6` is an output, never a call premise. The
theorem is applied with only the frozen input hypotheses. -/
example :
    let PK := tKB * tKBᴴ
    let D := -(tC0 * tE0ᴴ * tGBᴴ) + (Real.sqrt 6 : ℝ) • (tKC * tU * tKBᴴ)
    ‖D * PK‖ = Real.sqrt 6 ∧ True :=
  ⟨(completion_comparison_operator_bounds tE0 tB0 tC0 tKB tKC tGB tU tmB
      tKB_gram tKC_gram tB0KB tC0KC tGB_eq tU_mem tmB_pos tGB_norm_le).2.2,
    trivial⟩

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.completion_comparison_operator_bounds

end QuantumAlgorithm.Tests.MUB6ComparisonOperatorBoundRegression
