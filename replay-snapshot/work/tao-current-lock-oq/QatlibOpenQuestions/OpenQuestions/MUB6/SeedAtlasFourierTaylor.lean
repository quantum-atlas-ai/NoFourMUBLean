module

public import Qatlib.Papers.QLinearODE17.TaylorAnalysis.Theorem5Aux2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! Fourth-order Fourier estimates on a complete four-dimensional parameter ball.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FourierTaylor
open Qatlib.Papers.QLinearODE17.TaylorAnalysis

/-- A rounded Fourier coefficient may be used throughout the whole unitary phase trajectory. -/
theorem character_error (z a : ℂ) (t ε d : ℝ) (unit : ‖z‖ = 1) (approx : ‖z-a‖ ≤ ε) (angle : |t| ≤ d) :
    |(z * Complex.exp (Complex.I * (t : ℂ))).re - (a * taylorPoly 4 (Complex.I * (t : ℂ))).re| ≤
      ε + (1+ε)*d^5/120 := by
  let v := Complex.I*(t:ℂ)
  have real_zero : v.re = 0 := by simp [v]
  have unimod : ‖Complex.exp v‖ = 1 := by rw [Complex.norm_exp,real_zero,Real.exp_zero]
  have va : ‖a‖ ≤ 1+ε := by
    calc ‖a‖ = ‖z-(z-a)‖ := by rw [sub_sub_cancel]
         _ ≤ ‖z‖+‖z-a‖ := norm_sub_le ..
         _ ≤ 1+ε := by rw [unit]; linarith
  have remainder : ‖Complex.exp v-taylorPoly 4 v‖ ≤ d^5/120 := by
    have h := taylorPoly_defect_halfPlane 4 v real_zero.le
    have vn : ‖v‖ = |t| := by simp [v,Complex.norm_real,Real.norm_eq_abs]
    rw [vn] at h
    norm_num [Nat.factorial] at h
    exact h.trans (by gcongr)
  have shift : z*Complex.exp v-a*taylorPoly 4 v =
      (z-a)*Complex.exp v + a*(Complex.exp v-taylorPoly 4 v) := by ring
  calc _ = |(z*Complex.exp v-a*taylorPoly 4 v).re| := rfl
       _ ≤ ‖z*Complex.exp v-a*taylorPoly 4 v‖ := Complex.abs_re_le_norm _
       _ ≤ ε+(1+ε)*(d^5/120) := by
         rw [shift]
         apply (norm_add_le ..).trans
         rw [norm_mul,norm_mul,unimod,mul_one]
         exact add_le_add approx (mul_le_mul va remainder (norm_nonneg _) ((norm_nonneg _).trans va))
       _ = _ := by ring

/-- The aggregate Taylor error keeps the sharp fifth factorial for every mode, also for negative coefficients. -/
theorem sum_error {ι : Type*} [Fintype ι] (c t d : ι → ℝ) (z a : ι → ℂ) (ε : ℝ)
    (unit : ∀ i, ‖z i‖ = 1) (approx : ∀ i, ‖z i-a i‖ ≤ ε) (angle : ∀ i, |t i| ≤ d i) :
    |(∑ i, c i*(z i*Complex.exp (Complex.I*(t i:ℂ))).re) -
      ∑ i, c i*(a i*taylorPoly 4 (Complex.I*(t i:ℂ))).re| ≤
        ∑ i, |c i| *(ε+(1+ε)*(d i)^5/120) := by
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (character_error (z i) (a i) (t i) ε (d i) (unit i) (approx i) (angle i)) (abs_nonneg _)

/-- A power of a directional linear form is its ordered tensor contraction. -/
theorem power_sum (k : ℕ) (v : Fin 4 → ℝ) :
    (∑ i, v i)^k = ∑ p : Fin k → Fin 4, ∏ j, v (p j) := by
  classical
  simpa using Finset.sum_pow' (Finset.univ : Finset (Fin 4)) v k

/-- The Frobenius norm bounds an ordered derivative tensor along any unit-ball direction. -/
theorem contraction (k : ℕ) (A : (Fin k → Fin 4) → ℝ) (w : Fin 4 → ℝ) (W : ℝ)
    (ball : ∑ j, (w j)^2 ≤ 1) (bound : ∑ p, (A p)^2 ≤ W^2) (nonneg : 0 ≤ W) :
    |∑ p, A p * ∏ j, w (p j)| ≤ W := by
  classical
  have tensor_sq : (∑ p : Fin k → Fin 4, (∏ j, w (p j))^2) = (∑ i, (w i)^2)^k := by
    rw [power_sum k (fun i => (w i)^2)]
    simp only [Finset.prod_pow]
  have small : (∑ i, (w i)^2)^k ≤ 1 := pow_le_one₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) ball
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ A (fun p => ∏ j, w (p j))
  rw [tensor_sq] at cs
  have sq := cs.trans (mul_le_mul bound small (by positivity) (sq_nonneg W))
  rw [mul_one] at sq
  exact abs_le.mpr (abs_le_of_sq_le_sq' sq nonneg)

/-- Contracting the transformed moments agrees with summing the original directional powers. -/
theorem moments {ι : Type*} [Fintype ι] (k : ℕ) (c : ι → ℝ) (B : ι → Fin 4 → ℝ) (w : Fin 4 → ℝ) :
    (∑ i, c i*(∑ j, B i j*w j)^k) =
      ∑ p : Fin k → Fin 4, (∑ i, c i*∏ j, B i (p j)) * ∏ j, w (p j) := by
  classical
  simp_rw [power_sum k,Finset.mul_sum,Finset.prod_mul_distrib,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

#print axioms sum_error
#print axioms moments
run_cmd do
  for n in #[``sum_error,``contraction,``moments] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.FourierTaylor
