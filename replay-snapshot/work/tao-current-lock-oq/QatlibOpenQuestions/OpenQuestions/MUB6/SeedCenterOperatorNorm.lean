module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedBlockData
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

namespace QatlibDev.OpenQuestions.MUB6

private noncomputable def seedGramOffset (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, z; star z, 0]

private theorem seed_star_mul_self (z : ℂ) :
    (starRingEnd ℂ) z * z = (‖z‖ : ℂ) ^ 2 := by
  rw [← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private theorem seed_offset_gram (z : ℂ) :
    (seedGramOffset z)ᴴ * seedGramOffset z =
      (‖z‖ ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hLeft := seed_star_mul_self z
  have hRight : z * (starRingEnd ℂ) z = (‖z‖ : ℂ) ^ 2 := by
    rw [mul_comm]
    exact hLeft
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [seedGramOffset, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, Complex.real_smul, hLeft, hRight]

private theorem seed_offset_norm (z : ℂ) : ‖seedGramOffset z‖ = ‖z‖ := by
  letI : CStarAlgebra (Matrix (Fin 2) (Fin 2) ℂ) := {}
  have hSquare : ‖seedGramOffset z‖ ^ 2 = ‖z‖ ^ 2 := by
    calc
      ‖seedGramOffset z‖ ^ 2 =
          ‖(seedGramOffset z)ᴴ * seedGramOffset z‖ := by
        rw [Matrix.l2_opNorm_conjTranspose_mul_self, pow_two]
      _ = ‖(‖z‖ ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ :=
        congrArg norm (seed_offset_gram z)
      _ = ‖z‖ ^ 2 := by
        simp [norm_smul, Real.norm_of_nonneg (sq_nonneg ‖z‖)]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSquare

private theorem seed_shifted_offset_norm (z : ℂ) :
    ‖(2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + seedGramOffset z‖ =
      2 + ‖z‖ := by
  letI : CStarAlgebra (Matrix (Fin 2) (Fin 2) ℂ) := {}
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + seedGramOffset z
  have hUpper : ‖M‖ ≤ 2 + ‖z‖ := by
    calc
      ‖M‖ ≤ ‖(2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ +
          ‖seedGramOffset z‖ := norm_add_le _ _
      _ = 2 + ‖z‖ := by rw [seed_offset_norm]; simp [norm_smul]
  change ‖M‖ = 2 + ‖z‖
  apply le_antisymm hUpper
  by_cases hz : z = 0
  · have hOffset : seedGramOffset z = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [seedGramOffset, hz]
    dsimp only [M]
    rw [hOffset, add_zero]
    simp [hz, norm_smul]
  · let v : Fin 2 → ℂ := ![z, (‖z‖ : ℂ)]
    let w : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 v
    have hw : w ≠ 0 := by
      intro he
      have he0 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) => x 0) he
      apply hz
      simpa [w, v] using he0
    have hEigen : M *ᵥ v = (2 + ‖z‖ : ℝ) • v := by
      have hProduct := seed_star_mul_self z
      ext i
      fin_cases i <;>
        simp [M, seedGramOffset, v, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Matrix.smul_apply, Complex.real_smul, hProduct] <;>
        ring
    have hAction := Matrix.l2_opNorm_mulVec (𝕜 := ℂ) (m := Fin 2) (n := Fin 2) M w
    change ‖WithLp.toLp 2 (M *ᵥ v)‖ ≤ ‖M‖ * ‖w‖ at hAction
    rw [hEigen, WithLp.toLp_smul, norm_smul,
      Real.norm_of_nonneg (add_nonneg (by norm_num) (norm_nonneg z))] at hAction
    exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hw)).mp hAction

/-- The unrestricted complex offdiagonal shift norm, reusing the proved
center-norm core without restricting its input to a unit-phase family. -/
theorem seed_shifted_offdiagonal_operator_norm (z : ℂ) :
    ‖(2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        !![0, z; star z, 0]‖ = 2 + ‖z‖ := by
  simpa only [seedGramOffset] using seed_shifted_offset_norm z

/-- The actual unit-modulus seed center has the exact L2 operator norm from its Gram matrix. -/
theorem seed_center_operator_norm (a : ℂ) (ha : Complex.normSq a = 1) :
    ‖seedBlockE a‖ = Real.sqrt (2 + ‖(1 : ℂ) + a‖) := by
  have hUnit : (starRingEnd ℂ) a * a = (1 : ℂ) := by
    simpa only [ha, Complex.ofReal_one] using
      (Complex.normSq_eq_conj_mul_self (z := a)).symm
  have hGram : (seedBlockE a)ᴴ * seedBlockE a =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + seedGramOffset (1 + a) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [seedBlockE, seedGramOffset, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.smul_apply, Complex.real_smul, hUnit]
  have hSquare : ‖seedBlockE a‖ ^ 2 = 2 + ‖(1 : ℂ) + a‖ := by
    calc
      ‖seedBlockE a‖ ^ 2 = ‖(seedBlockE a)ᴴ * seedBlockE a‖ := by
        rw [Matrix.l2_opNorm_conjTranspose_mul_self, pow_two]
      _ = ‖(2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + seedGramOffset (1 + a)‖ :=
        congrArg norm hGram
      _ = 2 + ‖(1 : ℂ) + a‖ := seed_shifted_offset_norm (1 + a)
  rw [← Real.sqrt_sq (norm_nonneg (seedBlockE a)), hSquare]

end QatlibDev.OpenQuestions.MUB6
