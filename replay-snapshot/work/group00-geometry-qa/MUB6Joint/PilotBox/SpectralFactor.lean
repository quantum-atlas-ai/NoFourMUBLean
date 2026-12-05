import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.SpectralFactor
open Matrix

/-- Integer Gram defect after adding a positive semidefinite complement. -/
def defect {n : ℕ} (z : Matrix (Fin 21) (Fin n) ℤ)
    (f : Matrix (Fin 21) (Fin 21) ℤ) (center : ℤ) (i j : Fin 21) : ℤ :=
  (∑ k, z i k * z j k) + (∑ k, f i k * f j k) - (if i = j then center^2 else 0)

/-- Cast an integer certificate at the common dyadic scale. -/
noncomputable def scaled {n : ℕ} (scale : ℤ) (a : Matrix (Fin 21) (Fin n) ℤ) : Matrix (Fin 21) (Fin n) ℝ :=
  fun i j => (a i j : ℝ) / (scale : ℝ)

private theorem dot_scaled {n : ℕ} (scale : ℤ) (a : Matrix (Fin 21) (Fin n) ℤ) (i j : Fin 21) :
    (scaled scale a * (scaled scale a)ᵀ) i j = ((∑ k, a i k*a j k : ℤ) : ℝ) / (scale : ℝ)^2 := by
  change (∑ k, ((a i k : ℝ)/scale)*((a j k : ℝ)/scale)) = _
  simp only [Int.cast_sum, Int.cast_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem transpose_energy {n : ℕ} (a : Matrix (Fin 21) (Fin n) ℝ) (y : Fin 21 → ℝ) :
    (∑ j, ((aᵀ *ᵥ y) j)^2) = y ⬝ᵥ ((a*aᵀ) *ᵥ y) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.dotProduct_transpose_mulVec a]
  simp [dotProduct, pow_two]

/-- A rational complement factor bounds a rectangular matrix as a real Euclidean operator. -/
theorem certified_norm {n : ℕ} (z : Matrix (Fin 21) (Fin n) ℤ) (f : Matrix (Fin 21) (Fin 21) ℤ)
    (scale center : ℤ) (allowance : ℕ) (positive : 0 < scale) (cap : ℚ) (hc : 0 ≤ cap)
    (entry : ∀ i j, Int.natAbs (defect z f center i j) ≤ allowance)
    (margin : ((center : ℚ) / (scale : ℚ))^2 + 21 * ((allowance : ℚ) / (scale : ℚ)^2) ≤ cap^2)
    (x : Fin n → ℝ) :
    Real.sqrt (∑ k, (((scaled scale z) *ᵥ x) k)^2) ≤ (cap : ℝ) * Real.sqrt (∑ j, (x j)^2) := by
  let Z := scaled scale z
  let F := scaled scale f
  let s : ℝ := (center : ℝ) / (scale : ℝ)
  let D : Matrix (Fin 21) (Fin 21) ℝ := Z*Zᵀ + F*Fᵀ - s^2 • (1 : Matrix (Fin 21) (Fin 21) ℝ)
  let e : ℝ := (allowance : ℝ) / (scale : ℝ)^2
  have epos : 0 ≤ e := by positivity
  have hd (i j : Fin 21) : |D i j| ≤ e := by
    have hs : (0 : ℝ) < scale := by exact_mod_cast positive
    have sc : (0 : ℝ) < (scale : ℝ)^2 := sq_pos_of_pos hs
    have raw : D i j = (defect z f center i j : ℝ) / (scale : ℝ)^2 := by
      simp only [D,Z,F,s,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
        Matrix.one_apply,dot_scaled,defect,Int.cast_sub,Int.cast_add,Int.cast_ite,Int.cast_pow,Int.cast_zero]
      by_cases e : i = j <;> simp [e] <;> ring
    rw [raw, abs_div, abs_of_pos sc]
    apply (div_le_div_iff_of_pos_right sc).mpr
    have raw_entry : ((defect z f center i j).natAbs : ℝ) ≤ (allowance : ℝ) := by
      exact_mod_cast entry i j
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs] at raw_entry
    exact raw_entry
  have qm : s^2 + e*21 ≤ (cap : ℝ)^2 := by
    have bound := (Rat.cast_le (K := ℝ)).mpr margin
    simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_add, Rat.cast_div, Rat.cast_intCast,
      Rat.cast_natCast, Rat.cast_ofNat, s, e] at bound ⊢
    linarith only [bound]
  have tr (y : Fin 21 → ℝ) : (∑ j, ((Zᵀ *ᵥ y) j)^2) ≤ (cap : ℝ)^2 * ∑ i, (y i)^2 := by
    let S := ∑ i, |y i|
    have row (i : Fin 21) : |(D *ᵥ y) i| ≤ e*S := by
      change |∑ j, D i j*y j| ≤ _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hd i j) (abs_nonneg _)
    have err : y ⬝ᵥ (D *ᵥ y) ≤ e*S^2 := by
      calc
        _ ≤ ∑ i, |y i*(D *ᵥ y) i| := Finset.sum_le_sum fun i _ => le_abs_self _
        _ ≤ ∑ i, |y i| * (e*S) := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (row i) (abs_nonneg _)
        _ = S*(e*S) := (Finset.sum_mul ..).symm
        _ = _ := by ring
    have mean : S^2 ≤ 21*∑ i, (y i)^2 := by
      simpa only [S,one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_ofNat,mul_one,sq_abs] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 21 => (1:ℝ)) (fun i => |y i|)
    have eqn : y ⬝ᵥ (D *ᵥ y) = (∑ j, ((Zᵀ *ᵥ y) j)^2) +
        (∑ j, ((Fᵀ *ᵥ y) j)^2) - s^2 * ∑ i, (y i)^2 := by
      simp only [D, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, transpose_energy]
      congr 2
      simp [dotProduct,pow_two]
    have err' := err.trans (mul_le_mul_of_nonneg_left mean epos)
    rw [eqn] at err'
    have pos : 0 ≤ ∑ j, ((Fᵀ *ᵥ y) j)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have sy : 0 ≤ ∑ i, (y i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have tail := mul_le_mul_of_nonneg_right qm sy
    nlinarith only [err',pos,tail]
  let y := Z *ᵥ x
  have e : (∑ i, (y i)^2) = (Zᵀ *ᵥ y) ⬝ᵥ x := by
    rw [dotProduct_comm (Zᵀ *ᵥ y),Matrix.dotProduct_transpose_mulVec]
    change (∑ i, (y i)^2) = ∑ i,y i*(Z *ᵥ x) i
    simp only [show Z *ᵥ x = y from rfl,pow_two]
  have cx := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Zᵀ *ᵥ y) x
  change ((Zᵀ *ᵥ y) ⬝ᵥ x)^2 ≤ _ at cx
  rw [← e] at cx
  have sy : 0 ≤ ∑ i, (y i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have sx : 0 ≤ ∑ j, (x j)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have cap_pos : (0:ℝ) ≤ cap := by exact_mod_cast hc
  change Real.sqrt (∑ i, (y i)^2) ≤ (cap:ℝ)*Real.sqrt (∑ j, (x j)^2)
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg cap_pos (Real.sqrt_nonneg _))).mp
  rw [Real.sq_sqrt sy,mul_pow,Real.sq_sqrt sx]
  rcases sy.eq_or_lt with zero | positive
  · rw [← zero]; positivity
  · have g := cx.trans (mul_le_mul_of_nonneg_right (tr y) sx)
    exact (le_of_mul_le_mul_left (a := ∑ i, (y i)^2) (by nlinarith only [g]) positive)


#print axioms certified_norm
run_cmd do
  for ax in ← Lean.collectAxioms ``certified_norm do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.SpectralFactor
