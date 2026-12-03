module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix

namespace QatlibDev.OpenQuestions.MUB6

/-- Every four unit phases have sum of norm at most four, including the
constant-phase equality boundary. -/
theorem seed_unit_phase_sum_norm_le_four
    (p : Fin 4 → ℂ) (hp : ∀ i, Complex.normSq (p i) = 1) :
    ‖(∑ i : Fin 4, p i)‖ ≤ (4 : ℝ) := by
  have hNorm (i : Fin 4) : ‖p i‖ = 1 := by
    have hSq : ‖p i‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, hp i]
    nlinarith [norm_nonneg (p i)]
  calc
    ‖(∑ i : Fin 4, p i)‖ ≤ ∑ i : Fin 4, ‖p i‖ := norm_sum_le _ _
    _ = 4 := by simp [hNorm]

/-- The actual columns `(ones,p)` have the stated Gram and explicit inverse
frame when the sum has norm below four. The formula divides only by the
positive real determinant; a zero phase sum remains legal. -/
theorem seed_column_frame_explicit_inverse
    (p : Fin 4 → ℂ) (hp : ∀ i, Complex.normSq (p i) = 1)
    (hgap : ‖(∑ i : Fin 4, p i)‖ < 4) :
    let S : ℂ := ∑ i : Fin 4, p i
    let M : Matrix (Fin 4) (Fin 2) ℂ :=
      fun i j => if j = 0 then 1 else p i
    let d : ℝ := 16 - ‖S‖ ^ 2
    let G : Matrix (Fin 4) (Fin 2) ℂ :=
      fun i j => if j = 0 then
        ((4 : ℂ) - p i * (starRingEnd ℂ) S) / (d : ℂ)
      else ((4 : ℂ) * p i - S) / (d : ℂ)
    Mᴴ * M = !![4, S; (starRingEnd ℂ) S, 4] ∧
    0 < d ∧
    (Mᴴ * M).det = (d : ℂ) ∧
    IsUnit (Mᴴ * M).det ∧
    G = M * (Mᴴ * M)⁻¹ ∧
    Mᴴ * G = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    Gᴴ * M = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  let S : ℂ := ∑ i : Fin 4, p i
  let M : Matrix (Fin 4) (Fin 2) ℂ :=
    fun i j => if j = 0 then 1 else p i
  let d : ℝ := 16 - ‖S‖ ^ 2
  let G : Matrix (Fin 4) (Fin 2) ℂ :=
    fun i j => if j = 0 then
      ((4 : ℂ) - p i * (starRingEnd ℂ) S) / (d : ℂ)
    else ((4 : ℂ) * p i - S) / (d : ℂ)
  change Mᴴ * M = !![4, S; (starRingEnd ℂ) S, 4] ∧
    0 < d ∧ (Mᴴ * M).det = (d : ℂ) ∧
    IsUnit (Mᴴ * M).det ∧ G = M * (Mᴴ * M)⁻¹ ∧
    Mᴴ * G = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    Gᴴ * M = (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hPhase (i : Fin 4) : (starRingEnd ℂ) (p i) * p i = 1 := by
    simpa only [hp i, Complex.ofReal_one] using
      (Complex.normSq_eq_conj_mul_self (z := p i)).symm
  have hGram : Mᴴ * M = !![4, S; (starRingEnd ℂ) S, 4] := by
    ext i j
    rw [Matrix.mul_apply]
    simp_rw [Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j <;>
      simp [M, S, hPhase, map_sum]
  have hGap : ‖S‖ < 4 := hgap
  have hd : 0 < d := by
    dsimp only [d]
    nlinarith [norm_nonneg S]
  have hdC : (d : ℂ) ≠ 0 := by
    exact_mod_cast hd.ne'
  have hSNorm : S * (starRingEnd ℂ) S = ((‖S‖ ^ 2 : ℝ) : ℂ) := by
    calc
      S * (starRingEnd ℂ) S = (starRingEnd ℂ) S * S := mul_comm _ _
      _ = (Complex.normSq S : ℂ) :=
        (Complex.normSq_eq_conj_mul_self (z := S)).symm
      _ = ((‖S‖ ^ 2 : ℝ) : ℂ) :=
        congrArg (fun x : ℝ => (x : ℂ)) (Complex.normSq_eq_norm_sq S)
  have hNumerator : (16 : ℂ) - S * (starRingEnd ℂ) S = (d : ℂ) := by
    rw [hSNorm]
    dsimp only [d]
    rw [Complex.ofReal_sub]
    norm_num
  have hDet : (Mᴴ * M).det = (d : ℂ) := by
    rw [hGram, Matrix.det_fin_two]
    change (4 : ℂ) * 4 - S * (starRingEnd ℂ) S = (d : ℂ)
    simpa only [show (4 : ℂ) * 4 = 16 by norm_num] using hNumerator
  have hUnit : IsUnit (Mᴴ * M).det := by
    rw [hDet]
    exact isUnit_iff_ne_zero.mpr hdC
  let T : Matrix (Fin 2) (Fin 2) ℂ :=
    !![(4 : ℂ) / (d : ℂ), -S / (d : ℂ);
      -(starRingEnd ℂ) S / (d : ℂ), 4 / (d : ℂ)]
  have hRight : (Mᴴ * M) * T = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hGram]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals field_simp [hdC]
    all_goals ring_nf
    all_goals linear_combination hNumerator
  have hInverse : (Mᴴ * M)⁻¹ = T := Matrix.inv_eq_right_inv hRight
  have hG : G = M * T := by
    ext i j
    rw [Matrix.mul_apply]
    fin_cases j <;>
      simp [G, M, T, Fin.sum_univ_two] <;> ring
  have hGInverse : G = M * (Mᴴ * M)⁻¹ := by
    simpa only [hInverse] using hG
  have hMG : Mᴴ * G = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hG, ← Matrix.mul_assoc]
    exact hRight
  have hGM : Gᴴ * M = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have he := congrArg
      (fun A : Matrix (Fin 2) (Fin 2) ℂ => Aᴴ) hMG
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_one] using he
  exact ⟨hGram, hd, hDet, hUnit, hGInverse, hMG, hGM⟩

end QatlibDev.OpenQuestions.MUB6
