module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Qatlib.Concepts.ReferenceError.RefTraceError.TensorOperatorNorm

@[expose] public section

open Qatlib.Concepts.ReferenceError.RefTraceError

/-!
# Completion comparison operator bounds

The source max operator bounds for the Fin6 comparison rowblock.  Given only the
actual GB formula, column frames, kernel complements, a unitary comparison
parameter and a positive inverse-norm certificate, the comparison operator
`D = -(C0 * E0ᴴ * GBᴴ) + sqrt 6 • (KC * U * KBᴴ)` and the Fin6 rowblock
`R = fromCols C0 D` (columns in actual first-2 / last-4 order) satisfy

* `‖R‖ ≤ max (sqrt 6) (‖C0‖ * sqrt (1 + (‖E0‖ / mB) ^ 2))`
* `‖D‖ ≤ max (sqrt 6) (‖C0‖ * ‖E0‖ / mB)`
* `‖D * (KB * KBᴴ)‖ = sqrt 6`

No hypothesis on the generated midpoint or any unproved interface is consumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped Matrix Matrix.Norms.L2Operator

namespace QatlibDev.OpenQuestions.MUB6

private theorem gb_adjoint_mul_kernel
    (B0 : Matrix (Fin 2) (Fin 4) ℂ) (KB GB : Matrix (Fin 4) (Fin 2) ℂ)
    (hKernel : B0 * KB = 0) (hGB : GB = B0ᴴ * (B0 * B0ᴴ)⁻¹) :
    GBᴴ * KB = 0 := by
  have hExpand : GBᴴ = ((B0 * B0ᴴ)⁻¹)ᴴ * B0 := by
    rw [hGB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [hExpand, Matrix.mul_assoc, hKernel, Matrix.mul_zero]

private theorem norm_self_mul_conjTranspose
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) :
    ‖M * Mᴴ‖ = ‖M‖ * ‖M‖ := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (Mᴴ : Matrix n m ℂ)
  rw [Matrix.conjTranspose_conjTranspose] at h
  rw [Matrix.l2_opNorm_conjTranspose M] at h
  exact h

private theorem norm_isometry_fin2 {K : Matrix (Fin 4) (Fin 2) ℂ}
    (hK : Kᴴ * K = (1 : Matrix (Fin 2) (Fin 2) ℂ)) : ‖K‖ = 1 := by
  have hsq : ‖K‖ * ‖K‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self K, hK]
    exact Qatlib.Concepts.ReferenceError.RefTraceError.l2_norm_one_eq
  have hpow : ‖K‖ ^ 2 = 1 := by nlinarith
  rcases (sq_eq_one_iff (a := ‖K‖)).mp hpow with h | h
  · exact h
  · linarith [norm_nonneg K]

private theorem norm_isometry_fin2' {K : Matrix (Fin 2) (Fin 2) ℂ}
    (hK : Kᴴ * K = (1 : Matrix (Fin 2) (Fin 2) ℂ)) : ‖K‖ = 1 := by
  have hsq : ‖K‖ * ‖K‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self K, hK]
    exact Qatlib.Concepts.ReferenceError.RefTraceError.l2_norm_one_eq
  have hpow : ‖K‖ ^ 2 = 1 := by nlinarith
  rcases (sq_eq_one_iff (a := ‖K‖)).mp hpow with h | h
  · exact h
  · linarith [norm_nonneg K]

private theorem fromCols_rowGram (C : Matrix (Fin 4) (Fin 2) ℂ)
    (D : Matrix (Fin 4) (Fin 4) ℂ) :
    (Matrix.fromCols C D) * (Matrix.fromCols C D)ᴴ = C * Cᴴ + D * Dᴴ := by
  rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
    Matrix.fromCols_mul_fromRows]

private theorem submatrix_rowGram
    (M : Matrix (Fin 4) (Fin 2 ⊕ Fin 4) ℂ)
    (e : Fin 6 ≃ (Fin 2 ⊕ Fin 4)) :
    (M.submatrix id e) * (M.submatrix id e)ᴴ = M * Mᴴ := by
  have hsub : (M.submatrix id e) * (M.submatrix id e)ᴴ
      = (M * Mᴴ).submatrix id id := by
    rw [Matrix.conjTranspose_submatrix]
    exact Matrix.submatrix_mul_equiv (M := M) (N := Mᴴ)
      (e₁ := id) (e₂ := e) (e₃ := id)
  have hid : (M * Mᴴ).submatrix id id = M * Mᴴ := rfl
  rw [hsub, hid]

private theorem cstar_norm_add_eq_max
    {A B : Matrix (Fin 4) (Fin 4) ℂ}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hAB : A * B = 0) :
    ‖A + B‖ = max ‖A‖ ‖B‖ := by
  letI : CStarAlgebra (Matrix (Fin 4) (Fin 4) ℂ) := {}
  letI : NonUnitalCStarAlgebra (Matrix (Fin 4) (Fin 4) ℂ) :=
    CStarAlgebra.toNonUnitalCStarAlgebra (Matrix (Fin 4) (Fin 4) ℂ)
  exact IsSelfAdjoint.norm_add_eq_max hA hB hAB

/-- The source max operator bounds for the Fin6 comparison rowblock.
Inputs are only the actual GB formula, frames, kernels, a unitary parameter and
a positive inverse-norm certificate; no expected Gram, spectral, order or max
result is assumed. -/
theorem completion_comparison_operator_bounds
    (E0 : Matrix (Fin 2) (Fin 2) ℂ)
    (B0 : Matrix (Fin 2) (Fin 4) ℂ)
    (C0 : Matrix (Fin 4) (Fin 2) ℂ)
    (KB KC GB : Matrix (Fin 4) (Fin 2) ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (mB : ℝ)
    (hKB : KBᴴ * KB = (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (hKC : KCᴴ * KC = (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (hKernel : B0 * KB = 0)
    (hCRange : C0ᴴ * KC = 0)
    (hGB : GB = B0ᴴ * (B0 * B0ᴴ)⁻¹)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hmB : 0 < mB)
    (hGBnorm : ‖GB‖ ≤ 1 / mB) :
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
    ‖D * PK‖ = Real.sqrt 6 := by
  set PK : Matrix (Fin 4) (Fin 4) ℂ := KB * KBᴴ
  set Ds : Matrix (Fin 4) (Fin 4) ℂ := -(C0 * E0ᴴ * GBᴴ)
  set Dk : Matrix (Fin 4) (Fin 4) ℂ := (Real.sqrt 6 : ℝ) • (KC * U * KBᴴ)
  set D : Matrix (Fin 4) (Fin 4) ℂ := Ds + Dk
  set R : Matrix (Fin 4) (Fin 6) ℂ :=
    (Matrix.fromCols C0 D).submatrix id
      (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6).symm
  change ‖R‖ ≤ max (Real.sqrt 6)
      (‖C0‖ * Real.sqrt (1 + (‖E0‖ / mB) ^ 2)) ∧
    ‖D‖ ≤ max (Real.sqrt 6) (‖C0‖ * ‖E0‖ / mB) ∧
    ‖D * PK‖ = Real.sqrt 6
  set α : ℝ := ‖C0‖ * ‖E0‖ / mB
  set β : ℝ := ‖C0‖ * Real.sqrt (1 + (‖E0‖ / mB) ^ 2)
  have hGBKB : GBᴴ * KB = 0 := gb_adjoint_mul_kernel B0 KB GB hKernel hGB
  have hKBnorm : ‖KB‖ = 1 := norm_isometry_fin2 hKB
  have hKCnorm : ‖KC‖ = 1 := norm_isometry_fin2 hKC
  have hUU' : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff (n := (Fin 2)) (α := ℂ)).mp hU
  have hU'U : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff' (n := (Fin 2)) (α := ℂ)).mp hU
  have hUnorm : ‖U‖ = 1 := norm_isometry_fin2' hU'U
  -- D * PK = Dk, and ‖Dk‖ = sqrt 6.
  have hDsPK : Ds * PK = 0 := by
    dsimp only [Ds, PK]
    have hCore : (C0 * E0ᴴ * GBᴴ) * (KB * KBᴴ) = 0 := by
      have h1 : GBᴴ * (KB * KBᴴ) = 0 := by
        rw [← Matrix.mul_assoc, hGBKB, Matrix.zero_mul]
      simp only [Matrix.mul_assoc, h1, Matrix.mul_zero]
    rw [Matrix.neg_mul, hCore, neg_zero]
  have hDkPK : Dk * PK = Dk := by
    dsimp only [Dk, PK]
    have hCore : (KC * U * KBᴴ) * (KB * KBᴴ) = KC * U * KBᴴ := by
      have h1 : KBᴴ * (KB * KBᴴ) = KBᴴ := by
        rw [← Matrix.mul_assoc, hKB, Matrix.one_mul]
      simp only [Matrix.mul_assoc, h1]
    rw [Matrix.smul_mul, hCore]
  have hDPK : D * PK = Dk := by
    dsimp only [D]
    rw [Matrix.add_mul, hDsPK, hDkPK, zero_add]
  have hDkNorm : ‖Dk‖ = Real.sqrt 6 := by
    have hKerNorm : ‖KC * U * KBᴴ‖ = 1 := by
      have hgram : ((KC * U * KBᴴ)ᴴ) * (KC * U * KBᴴ) = KB * KBᴴ := by
        have h1 : ((KC * U * KBᴴ)ᴴ) = KB * Uᴴ * KCᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
        rw [h1]
        have h2 : (KB * Uᴴ * KCᴴ) * (KC * U * KBᴴ) = KB * (Uᴴ * U) * KBᴴ := by
          have hinner : KCᴴ * (KC * (U * KBᴴ)) = U * KBᴴ := by
            rw [← Matrix.mul_assoc, hKC, Matrix.one_mul]
          simp only [Matrix.mul_assoc, hinner]
        rw [h2, hU'U, Matrix.mul_one]
      have hsq : ‖KC * U * KBᴴ‖ * ‖KC * U * KBᴴ‖ = 1 := by
        rw [← Matrix.l2_opNorm_conjTranspose_mul_self (KC * U * KBᴴ), hgram]
        rw [norm_self_mul_conjTranspose, hKBnorm, one_mul]
      have hpow : ‖KC * U * KBᴴ‖ ^ 2 = 1 := by nlinarith
      rcases (sq_eq_one_iff (a := ‖KC * U * KBᴴ‖)).mp hpow with h | h
      · exact h
      · linarith [norm_nonneg (KC * U * KBᴴ)]
    dsimp only [Dk]
    rw [norm_smul, hKerNorm, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 6)]
  -- Adjoint formulas for the two comparison pieces.
  have hDsAdj : Dsᴴ = -(GB * E0 * C0ᴴ) := by
    dsimp only [Ds]
    simp only [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hDkAdj : Dkᴴ = (Real.sqrt 6 : ℝ) • (KB * Uᴴ * KCᴴ) := by
    dsimp only [Dk]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, star_trivial, Matrix.mul_assoc]
  have hDsKC : Dsᴴ * KC = 0 := by
    rw [hDsAdj]
    have hCK : C0ᴴ * KC = 0 := hCRange
    have h1 : (GB * E0 * C0ᴴ) * KC = 0 := by
      simp only [Matrix.mul_assoc, hCK, Matrix.mul_zero]
    rw [Matrix.neg_mul, h1, neg_zero]
  have hDsDk : Ds * Dkᴴ = 0 := by
    rw [hDkAdj]
    dsimp only [Ds]
    have hCore : (C0 * E0ᴴ * GBᴴ) * (KB * Uᴴ * KCᴴ) = 0 := by
      have h1 : GBᴴ * (KB * (Uᴴ * KCᴴ)) = 0 := by
        rw [← Matrix.mul_assoc, hGBKB, Matrix.zero_mul]
      simp only [Matrix.mul_assoc, h1, Matrix.mul_zero]
    calc
      (-(C0 * E0ᴴ * GBᴴ)) * ((Real.sqrt 6 : ℝ) • (KB * Uᴴ * KCᴴ))
          = -((Real.sqrt 6 : ℝ) • ((C0 * E0ᴴ * GBᴴ) * (KB * Uᴴ * KCᴴ))) := by
        rw [Matrix.neg_mul, Matrix.mul_smul]
      _ = -((Real.sqrt 6 : ℝ) • 0) := by rw [hCore]
      _ = 0 := by simp
  have hDkDs : Dk * Dsᴴ = 0 := by
    have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => Mᴴ) hDsDk
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] at h
    exact h
  have hDkDk : Dk * Dkᴴ = (6 : ℝ) • (KC * KCᴴ) := by
    rw [hDkAdj]
    dsimp only [Dk]
    have hCore : (KC * U * KBᴴ) * (KB * Uᴴ * KCᴴ) = KC * KCᴴ := by
      have hKBKB : KBᴴ * KB = 1 := hKB
      have h1 : KBᴴ * (KB * (Uᴴ * KCᴴ)) = Uᴴ * KCᴴ := by
        rw [← Matrix.mul_assoc, hKBKB, Matrix.one_mul]
      calc
        (KC * U * KBᴴ) * (KB * Uᴴ * KCᴴ)
            = KC * (U * (KBᴴ * (KB * (Uᴴ * KCᴴ)))) := by
          simp only [Matrix.mul_assoc]
        _ = KC * (U * (Uᴴ * KCᴴ)) := by rw [h1]
        _ = KC * ((U * Uᴴ) * KCᴴ) := by simp only [Matrix.mul_assoc]
        _ = KC * KCᴴ := by rw [hUU', Matrix.one_mul]
    rw [Matrix.smul_mul, Matrix.mul_smul, hCore, smul_smul,
      Real.mul_self_sqrt (by norm_num)]
  have hDD : D * Dᴴ = Ds * Dsᴴ + (6 : ℝ) • (KC * KCᴴ) := by
    dsimp only [D]
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      hDsDk, hDkDs, hDkDk]
    abel
  -- Self-adjoint Gram pieces with zero product.
  have hDsGramSA : IsSelfAdjoint (Ds * Dsᴴ) := IsSelfAdjoint.mul_star_self Ds
  have hKcGramSA : IsSelfAdjoint ((6 : ℝ) • (KC * KCᴴ)) := by
    have hbase : IsSelfAdjoint (KC * KCᴴ) := by
      refine isSelfAdjoint_iff.mpr ?_
      show (KC * KCᴴ)ᴴ = KC * KCᴴ
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    refine isSelfAdjoint_iff.mpr ?_
    show ((6 : ℝ) • (KC * KCᴴ))ᴴ = (6 : ℝ) • (KC * KCᴴ)
    rw [Matrix.conjTranspose_smul, star_trivial]
    rw [← Matrix.star_eq_conjTranspose, hbase]
  have hGramProd : (Ds * Dsᴴ) * ((6 : ℝ) • (KC * KCᴴ)) = 0 := by
    calc
      (Ds * Dsᴴ) * ((6 : ℝ) • (KC * KCᴴ))
          = (6 : ℝ) • ((Ds * (Dsᴴ * KC)) * KCᴴ) := by
        simp only [Matrix.mul_smul, Matrix.mul_assoc]
      _ = 0 := by
        rw [hDsKC, Matrix.mul_zero, Matrix.zero_mul, smul_zero]
  have hDsGramNorm : ‖Ds * Dsᴴ‖ = ‖Ds‖ * ‖Ds‖ :=
    norm_self_mul_conjTranspose Ds
  have hKcGramNorm : ‖(6 : ℝ) • (KC * KCᴴ)‖ = 6 := by
    rw [norm_smul, norm_self_mul_conjTranspose, hKCnorm, mul_one]
    rw [Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
    norm_num
  -- ‖Ds‖ ≤ α.
  have hα : 0 ≤ α := by
    dsimp only [α]
    exact div_nonneg (mul_nonneg (norm_nonneg C0) (norm_nonneg E0)) hmB.le
  have hDsBound : ‖Ds‖ ≤ α := by
    have hE : ‖E0ᴴ‖ = ‖E0‖ := Matrix.l2_opNorm_conjTranspose E0
    have hGBadj : ‖GBᴴ‖ = ‖GB‖ := Matrix.l2_opNorm_conjTranspose GB
    dsimp only [Ds, α]
    rw [norm_neg]
    calc
      ‖C0 * E0ᴴ * GBᴴ‖
          ≤ ‖C0‖ * ‖E0ᴴ * GBᴴ‖ := by
            rw [Matrix.mul_assoc]
            exact Matrix.l2_opNorm_mul C0 (E0ᴴ * GBᴴ)
      _ ≤ ‖C0‖ * (‖E0ᴴ‖ * ‖GBᴴ‖) :=
        mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul E0ᴴ GBᴴ) (norm_nonneg C0)
      _ = ‖C0‖ * (‖E0‖ * ‖GB‖) := by rw [hE, hGBadj]
      _ ≤ ‖C0‖ * (‖E0‖ * (1 / mB)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hGBnorm (norm_nonneg E0)) (norm_nonneg C0)
      _ = ‖C0‖ * ‖E0‖ / mB := by ring
  -- ‖D‖² = max ‖Ds‖² 6 ≤ (max √6 α)².
  have hDDnorm : ‖D * Dᴴ‖ = max (‖Ds‖ * ‖Ds‖) 6 := by
    rw [hDD, cstar_norm_add_eq_max hDsGramSA hKcGramSA hGramProd,
      hDsGramNorm, hKcGramNorm]
  have hDsq : ‖D‖ * ‖D‖ = max (‖Ds‖ * ‖Ds‖) 6 := by
    have h := norm_self_mul_conjTranspose D
    rw [hDDnorm] at h
    exact h.symm
  have hD : ‖D‖ ≤ max (Real.sqrt 6) α := by
    have hsq : ‖D‖ * ‖D‖ ≤ max (Real.sqrt 6) α * max (Real.sqrt 6) α := by
      rw [hDsq]
      have h1 : ‖Ds‖ * ‖Ds‖ ≤ α * α :=
        mul_le_mul hDsBound hDsBound (norm_nonneg Ds) hα
      have h2 : (6:ℝ) ≤ max (Real.sqrt 6) α * max (Real.sqrt 6) α := by
        have : (Real.sqrt 6 : ℝ) * Real.sqrt 6
            ≤ max (Real.sqrt 6) α * max (Real.sqrt 6) α :=
          mul_le_mul (le_max_left _ _) (le_max_left _ _)
            (Real.sqrt_nonneg 6)
            (le_trans (Real.sqrt_nonneg 6) (le_max_left _ _))
        rwa [Real.mul_self_sqrt (by norm_num)] at this
      have h3 : α * α ≤ max (Real.sqrt 6) α * max (Real.sqrt 6) α :=
        mul_le_mul (le_max_right _ _) (le_max_right _ _) hα
          (le_trans hα (le_max_right _ _))
      exact max_le (le_trans h1 h3) h2
    have hDsq2 : ‖D‖ ^ 2 ≤ (max (Real.sqrt 6) α) ^ 2 := by
      rw [pow_two, pow_two]
      exact hsq
    have : ‖D‖ ≤ Real.sqrt ((max (Real.sqrt 6) α) ^ 2) :=
      Real.le_sqrt_of_sq_le hDsq2
    rw [Real.sqrt_sq (le_trans (Real.sqrt_nonneg 6) (le_max_left _ _))] at this
    exact this
  -- R row Gram = C0 C0ᴴ + Ds Dsᴴ + 6 • KC KCᴴ, split as inner + kernel.
  have hRR : R * Rᴴ = C0 * C0ᴴ + D * Dᴴ := by
    dsimp only [R]
    rw [submatrix_rowGram, fromCols_rowGram]
  have hSplit : C0 * C0ᴴ + D * Dᴴ
      = (C0 * C0ᴴ + Ds * Dsᴴ) + (6 : ℝ) • (KC * KCᴴ) := by
    rw [hDD]
    abel
  have hSpanSA : IsSelfAdjoint (C0 * C0ᴴ) := by
    refine isSelfAdjoint_iff.mpr ?_
    show (C0 * C0ᴴ)ᴴ = C0 * C0ᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hInnerSA : IsSelfAdjoint (C0 * C0ᴴ + Ds * Dsᴴ) :=
    hSpanSA.add hDsGramSA
  have hSpanKcProd : (C0 * C0ᴴ) * ((6 : ℝ) • (KC * KCᴴ)) = 0 := by
    have hC0KC : C0ᴴ * KC = 0 := hCRange
    have h1 : C0 * (C0ᴴ * KC) = 0 := by rw [hC0KC, Matrix.mul_zero]
    calc
      (C0 * C0ᴴ) * ((6 : ℝ) • (KC * KCᴴ))
          = (6 : ℝ) • ((C0 * (C0ᴴ * KC)) * KCᴴ) := by
        simp only [Matrix.mul_smul, Matrix.mul_assoc]
      _ = 0 := by rw [h1, Matrix.zero_mul, smul_zero]
  have hInnerKc : (C0 * C0ᴴ + Ds * Dsᴴ) * ((6 : ℝ) • (KC * KCᴴ)) = 0 := by
    rw [Matrix.add_mul, hSpanKcProd, hGramProd, add_zero]
  have hC0GramNorm : ‖C0 * C0ᴴ‖ = ‖C0‖ * ‖C0‖ :=
    norm_self_mul_conjTranspose C0
  have hInnerNorm : ‖C0 * C0ᴴ + Ds * Dsᴴ‖ ≤ ‖C0‖ * ‖C0‖ + ‖Ds‖ * ‖Ds‖ := by
    calc
      _ ≤ ‖C0 * C0ᴴ‖ + ‖Ds * Dsᴴ‖ := norm_add_le _ _
      _ = ‖C0‖ * ‖C0‖ + ‖Ds‖ * ‖Ds‖ := by rw [hC0GramNorm, hDsGramNorm]
  have hInnerTarget : ‖C0‖ * ‖C0‖ + ‖Ds‖ * ‖Ds‖ ≤ ‖C0‖ * ‖C0‖ * (1 + (‖E0‖ / mB) ^ 2) := by
    have h2 : ‖Ds‖ * ‖Ds‖ ≤ α * α :=
      mul_le_mul hDsBound hDsBound (norm_nonneg Ds) hα
    have hαsq : α * α = ‖C0‖ * ‖C0‖ * ((‖E0‖ / mB) * (‖E0‖ / mB)) := by
      dsimp only [α]
      ring
    have h5 : 0 ≤ ‖C0‖ * ‖C0‖ := mul_nonneg (norm_nonneg C0) (norm_nonneg C0)
    have h6 : (‖E0‖ / mB) * (‖E0‖ / mB) = (‖E0‖ / mB) ^ 2 := (pow_two _).symm
    rw [hαsq, h6] at h2
    nlinarith
  have hInnerBound : ‖C0 * C0ᴴ + Ds * Dsᴴ‖ ≤ ‖C0‖ * ‖C0‖ * (1 + (‖E0‖ / mB) ^ 2) :=
    le_trans hInnerNorm hInnerTarget
  have hRRnorm : ‖R * Rᴴ‖ = max (‖C0 * C0ᴴ + Ds * Dsᴴ‖) 6 := by
    rw [hRR, hSplit, cstar_norm_add_eq_max hInnerSA hKcGramSA hInnerKc,
      hKcGramNorm]
  have hRsq : ‖R‖ * ‖R‖ = max (‖C0 * C0ᴴ + Ds * Dsᴴ‖) 6 := by
    have h := norm_self_mul_conjTranspose R
    rw [hRRnorm] at h
    exact h.symm
  have hβ : 0 ≤ β := by
    dsimp only [β]
    exact mul_nonneg (norm_nonneg C0)
      (Real.sqrt_nonneg (1 + (‖E0‖ / mB) ^ 2))
  have hβsq : β * β = ‖C0‖ * ‖C0‖ * (1 + (‖E0‖ / mB) ^ 2) := by
    dsimp only [β]
    have hs : 0 ≤ 1 + (‖E0‖ / mB) ^ 2 := by
      have : 0 ≤ (‖E0‖ / mB) ^ 2 := sq_nonneg _
      nlinarith
    have hss : Real.sqrt (1 + (‖E0‖ / mB) ^ 2) * Real.sqrt (1 + (‖E0‖ / mB) ^ 2)
        = 1 + (‖E0‖ / mB) ^ 2 := Real.mul_self_sqrt hs
    nlinarith [mul_nonneg (norm_nonneg C0) (norm_nonneg C0)]
  have hR : ‖R‖ ≤ max (Real.sqrt 6) β := by
    have hsq : ‖R‖ * ‖R‖ ≤ max (Real.sqrt 6) β * max (Real.sqrt 6) β := by
      rw [hRsq]
      have h1 : ‖C0 * C0ᴴ + Ds * Dsᴴ‖ ≤ β * β := by
        rw [hβsq]
        exact hInnerBound
      have h2 : (6:ℝ) ≤ max (Real.sqrt 6) β * max (Real.sqrt 6) β := by
        have : (Real.sqrt 6 : ℝ) * Real.sqrt 6
            ≤ max (Real.sqrt 6) β * max (Real.sqrt 6) β :=
          mul_le_mul (le_max_left _ _) (le_max_left _ _)
            (Real.sqrt_nonneg 6)
            (le_trans (Real.sqrt_nonneg 6) (le_max_left _ _))
        rwa [Real.mul_self_sqrt (by norm_num)] at this
      have h3 : β * β ≤ max (Real.sqrt 6) β * max (Real.sqrt 6) β :=
        mul_le_mul (le_max_right _ _) (le_max_right _ _) hβ
          (le_trans hβ (le_max_right _ _))
      exact max_le (le_trans h1 h3) h2
    have hRsq2 : ‖R‖ ^ 2 ≤ (max (Real.sqrt 6) β) ^ 2 := by
      rw [pow_two, pow_two]
      exact hsq
    have : ‖R‖ ≤ Real.sqrt ((max (Real.sqrt 6) β) ^ 2) :=
      Real.le_sqrt_of_sq_le hRsq2
    rw [Real.sqrt_sq (le_trans (Real.sqrt_nonneg 6) (le_max_left _ _))] at this
    exact this
  refine ⟨hR, hD, ?_⟩
  rw [hDPK, hDkNorm]

end QatlibDev.OpenQuestions.MUB6
