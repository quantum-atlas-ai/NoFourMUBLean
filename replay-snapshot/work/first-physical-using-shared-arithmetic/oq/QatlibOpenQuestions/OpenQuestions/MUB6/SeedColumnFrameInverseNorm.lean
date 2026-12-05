module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedColumnFrameInverse
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedCenterOperatorNorm
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace QatlibDev.OpenQuestions.MUB6

/-- The actual explicit inverse frame has the exact reciprocal gap norm.
The proof also covers a zero phase sum without dividing by that sum. -/
theorem seed_column_frame_inverse_operator_norm
    (p : Fin 4 → ℂ) (hp : ∀ i, Complex.normSq (p i) = 1)
    (hgap : ‖(∑ i : Fin 4, p i)‖ < 4) :
    let S : ℂ := ∑ i : Fin 4, p i
    let d : ℝ := 16 - ‖S‖ ^ 2
    let G : Matrix (Fin 4) (Fin 2) ℂ :=
      fun i j => if j = 0 then
        ((4 : ℂ) - p i * (starRingEnd ℂ) S) / (d : ℂ)
      else ((4 : ℂ) * p i - S) / (d : ℂ)
    ‖G‖ = 1 / Real.sqrt (4 - ‖S‖) := by
  letI : CStarAlgebra (Matrix (Fin 2) (Fin 2) ℂ) := {}
  let S : ℂ := ∑ i : Fin 4, p i
  let M : Matrix (Fin 4) (Fin 2) ℂ :=
    fun i j => if j = 0 then 1 else p i
  let d : ℝ := 16 - ‖S‖ ^ 2
  let G : Matrix (Fin 4) (Fin 2) ℂ :=
    fun i j => if j = 0 then
      ((4 : ℂ) - p i * (starRingEnd ℂ) S) / (d : ℂ)
    else ((4 : ℂ) * p i - S) / (d : ℂ)
  change ‖G‖ = 1 / Real.sqrt (4 - ‖S‖)
  have hFacts := seed_column_frame_explicit_inverse p hp hgap
  change Mᴴ * M = !![4, S; (starRingEnd ℂ) S, 4] ∧
    0 < d ∧ (Mᴴ * M).det = (d : ℂ) ∧
    IsUnit (Mᴴ * M).det ∧ G = M * (Mᴴ * M)⁻¹ ∧
    Mᴴ * G = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    Gᴴ * M = (1 : Matrix (Fin 2) (Fin 2) ℂ) at hFacts
  rcases hFacts with ⟨hGram, hd, hDet, _, hG, hMG, _⟩
  let Q : Matrix (Fin 2) (Fin 2) ℂ := (Mᴴ * M)⁻¹
  have hGramStar : (Mᴴ * M)ᴴ = Mᴴ * M := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hQStar : Qᴴ = Q := by
    dsimp only [Q]
    rw [Matrix.conjTranspose_nonsing_inv, hGramStar]
  have hGQ : G = M * Q := hG
  have hGG : Gᴴ * G = Q := by
    calc
      Gᴴ * G = (M * Q)ᴴ * G :=
        congrArg (fun X : Matrix (Fin 4) (Fin 2) ℂ => Xᴴ * G) hGQ
      _ = Qᴴ * (Mᴴ * G) := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Q := by rw [hMG, Matrix.mul_one, hQStar]
  let J : Matrix (Fin 2) (Fin 2) ℂ :=
    !![4, -S; -(starRingEnd ℂ) S, 4]
  have hQFormula : Q = (d⁻¹ : ℝ) • J := by
    dsimp only [Q]
    rw [Matrix.inv_def, hDet, hGram, Matrix.adjugate_fin_two_of,
      Ring.inverse_eq_inv]
    ext i j
    simp only [J, Matrix.smul_apply, Complex.real_smul,
      Complex.ofReal_inv, smul_eq_mul]
  let z : ℂ := -S / 2
  let T : Matrix (Fin 2) (Fin 2) ℂ :=
    (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + !![0, z; star z, 0]
  have hStarZ : star z = -(starRingEnd ℂ) S / 2 := by
    dsimp only [z]
    rw [star_div₀, star_neg, star_ofNat, Complex.star_def]
  have hJFactor : J = (2 : ℝ) • T := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [J, T, hStarZ, z, Matrix.smul_apply, Complex.real_smul] <;>
      ring
  have hZNorm : ‖z‖ = ‖S‖ / 2 := by
    simp [z]
  have hTNorm : ‖T‖ = 2 + ‖z‖ :=
    seed_shifted_offdiagonal_operator_norm z
  have hJNorm : ‖J‖ = 4 + ‖S‖ := by
    rw [hJFactor, norm_smul, hTNorm, hZNorm]
    norm_num
    ring
  have hDelta : 0 < 4 - ‖S‖ := sub_pos.mpr hgap
  have hPlus : 0 < 4 + ‖S‖ :=
    add_pos_of_pos_of_nonneg (by norm_num) (norm_nonneg S)
  have hdFactor : d = (4 - ‖S‖) * (4 + ‖S‖) := by
    dsimp only [d]
    ring
  have hQNorm : ‖Q‖ = (4 - ‖S‖)⁻¹ := by
    rw [hQFormula, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hd.le), hJNorm, hdFactor]
    field_simp [hDelta.ne', hPlus.ne']
  have hSquare : ‖G‖ ^ 2 = (4 - ‖S‖)⁻¹ := by
    calc
      ‖G‖ ^ 2 = ‖Gᴴ * G‖ := by
        rw [Matrix.l2_opNorm_conjTranspose_mul_self, pow_two]
      _ = ‖Q‖ := congrArg norm hGG
      _ = (4 - ‖S‖)⁻¹ := hQNorm
  calc
    ‖G‖ = Real.sqrt (‖G‖ ^ 2) := (Real.sqrt_sq (norm_nonneg G)).symm
    _ = Real.sqrt ((4 - ‖S‖)⁻¹) := congrArg Real.sqrt hSquare
    _ = (Real.sqrt (4 - ‖S‖))⁻¹ := Real.sqrt_inv _
    _ = 1 / Real.sqrt (4 - ‖S‖) := (one_div _).symm

end QatlibDev.OpenQuestions.MUB6
