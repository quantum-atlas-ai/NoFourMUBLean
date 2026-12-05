module

public import QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Fraction-free Gram bounds for the four real tangent parameters
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer

namespace QatlibOpenQuestions.MUB6.TangentGram

abbrev Square (n : Nat) := Fin n → Fin n → ℤ

def reduce {n : Nat} (a : Square (n + 1)) : Square n := fun i j =>
  a 0 0 * a i.succ j.succ - a i.succ 0 * a 0 j.succ

/-- Positive pivots of the fraction-free Schur recursion. -/
def pivotCheck : (n : Nat) → Square n → Bool
  | 0, _ => true
  | n+1, a => decide (0 < a 0 0) && pivotCheck n (reduce a)

noncomputable def realForm {n : Nat} (a : Square n) (x : Fin n → ℝ) : ℝ :=
  quad (fun i j => (a i j : ℝ)) x

theorem pivot_nonneg {n : Nat} (a : Square n) (symm : ∀ i j, a i j = a j i)
    (ok : pivotCheck n a = true) (x : Fin n → ℝ) : 0 ≤ realForm a x := by
  induction n with
  | zero => simp [realForm, quad]
  | succ n ih =>
    simp only [pivotCheck, Bool.and_eq_true, decide_eq_true_eq] at ok
    let b : Fin n → ℝ := fun i => (a 0 i.succ : ℝ)
    let y : Fin n → ℝ := fun i => x i.succ
    let v : ℝ := ∑ i, b i * y i
    let t : ℝ := quad (fun i j : Fin n => (a i.succ j.succ : ℝ)) y
    have sym0 (i : Fin n) : a i.succ 0 = a 0 i.succ := symm _ _
    have hSym : ∀ i j, reduce a i j = reduce a j i := by
      intro i j
      unfold reduce
      rw [symm i.succ j.succ, sym0 i, sym0 j]
      ring
    have hr := ih (reduce a) hSym ok.2 y
    have hp : (0 : ℝ) < a 0 0 := by exact_mod_cast ok.1
    have row : (∑ i : Fin n, (a 0 i.succ : ℝ) * x 0 * x i.succ) = x 0 * v := by
      rw [show v = ∑ i : Fin n, (a 0 i.succ : ℝ) * x i.succ from rfl, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have col : (∑ i : Fin n, (a i.succ 0 : ℝ) * x i.succ * x 0) = v * x 0 := by
      simp only [sym0, v, b, y, Finset.sum_mul]
    have split : realForm a x = (a 0 0 : ℝ) * x 0 * x 0 + x 0 * v + v * x 0 + t := by
      simp only [realForm, quad, Fin.sum_univ_succ, Finset.sum_add_distrib, row, col]
      dsimp only [t, quad, y]
      ring
    have red : realForm (reduce a) y = (a 0 0 : ℝ) * t - v^2 := by
      dsimp only [realForm, reduce, v, t]
      push_cast
      rw [← quad_scalar, ← quad_row]
      simp only [b, sym0, quad, sub_mul, Finset.sum_sub_distrib]
    have ident : (a 0 0 : ℝ) * realForm a x =
        ((a 0 0 : ℝ) * x 0 + v)^2 + realForm (reduce a) y := by rw [split, red]; ring
    have h := add_nonneg (sq_nonneg ((a 0 0 : ℝ) * x 0 + v)) hr
    rw [← ident] at h
    exact nonneg_of_mul_nonneg_right h hp

def gap {m : Type*} [Fintype m] (u : m → Fin 4 → ℤ) (bound : ℤ) : Square 4 :=
  fun i j => (if i = j then bound^2 else 0) - ∑ r, u r i * u r j

/-- The integer test bounds every real four-parameter vector at once. -/
theorem energy_le {m : Type*} [Fintype m] (u : m → Fin 4 → ℤ) (bound : ℤ)
    (ok : pivotCheck 4 (gap u bound) = true) (w : Fin 4 → ℝ) :
    (∑ r, (∑ i, (u r i : ℝ) * w i)^2) ≤ (bound : ℝ)^2 * ∑ i, (w i)^2 := by
  have symm : ∀ i j, gap u bound i j = gap u bound j i := by
    intro i j
    simp only [gap, eq_comm, mul_comm]
  have h := pivot_nonneg (gap u bound) symm ok w
  have diag : quad (fun i j : Fin 4 => if i = j then (bound : ℝ)^2 else 0) w =
      (bound : ℝ)^2 * ∑ i, (w i)^2 := by
    simp [quad, ite_mul, Finset.mul_sum, pow_two, mul_assoc]
  have gram : quad (fun i j => ∑ r, (u r i : ℝ) * (u r j : ℝ)) w =
      ∑ r, (∑ i, (u r i : ℝ) * w i)^2 := by
    rw [quad_sum]
    simp only [quad_row]
  rw [← diag, ← gram]
  have he : realForm (gap u bound) w =
      quad (fun i j : Fin 4 => if i = j then (bound : ℝ)^2 else 0) w -
      quad (fun i j => ∑ r, (u r i : ℝ) * (u r j : ℝ)) w := by
    simp [realForm, gap, quad, sub_mul, Finset.sum_sub_distrib]
  linarith

/-- All entries of U and both source thresholds use the same positive scale. -/
structure Frame where
  den : ℕ
  u : Fin 6 → Fin 6 → Fin 4 → ℤ
  t : ℤ
  lam : ℤ

def Frame.check (f : Frame) : Bool := decide
  (0 < f.den ∧ 0 ≤ f.t ∧ 0 ≤ f.lam ∧
    (∀ j, pivotCheck 4 (gap (fun i => f.u i j) f.t) = true) ∧
    pivotCheck 4 (gap (fun ij : Fin 6 × Fin 6 => f.u ij.1 ij.2) f.lam) = true)

noncomputable def Frame.tangent (f : Frame) (w : Fin 4 → ℝ) (i j : Fin 6) : ℝ :=
  ∑ k, ((f.u i j k : ℝ) / f.den) * w k

private theorem physical_bound {m : Type*} [Fintype m] (u : m → Fin 4 → ℤ) (bound : ℤ)
    (d : ℕ) (hd : 0 < d) (hb : 0 ≤ bound) (ok : pivotCheck 4 (gap u bound) = true)
    (w : Fin 4 → ℝ) :
    Real.sqrt (∑ r, (∑ k, ((u r k : ℝ) / d) * w k)^2) ≤
      ((bound : ℝ) / d) * Real.sqrt (∑ k, (w k)^2) := by
  have hr : 0 < (d : ℝ) := by exact_mod_cast hd
  have hbr : 0 ≤ (bound : ℝ) := by exact_mod_cast hb
  have energy := Real.sqrt_le_sqrt (energy_le u bound ok w)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hbr] at energy
  have rew (r : m) : (∑ k, ((u r k : ℝ) / d) * w k) =
      (∑ k, (u r k : ℝ) * w k) / d := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp_rw [rew, div_pow]
  rw [← Finset.sum_div, Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.sqrt_sq hr.le]
  calc _ ≤ ((bound : ℝ) * Real.sqrt (∑ k, (w k)^2)) / d :=
          div_le_div_of_nonneg_right energy hr.le
       _ = _ := by ring

/-- The two nonnegativity fields, all six column bounds, and the full
Frobenius bound for every real tangent in the original atlas coordinates. -/
theorem Frame.bounds (f : Frame) (ok : f.check = true) :
    0 ≤ (f.t : ℝ) / f.den ∧ 0 ≤ (f.lam : ℝ) / f.den ∧
    (∀ (w : Fin 4 → ℝ) (j : Fin 6), Real.sqrt (∑ i, (f.tangent w i j)^2) ≤
      ((f.t : ℝ)/f.den) * Real.sqrt (∑ k, (w k)^2)) ∧
    (∀ w : Fin 4 → ℝ, Real.sqrt (∑ ij : Fin 6 × Fin 6, (f.tangent w ij.1 ij.2)^2) ≤
      ((f.lam : ℝ)/f.den) * Real.sqrt (∑ k, (w k)^2)) := by
  simp only [Frame.check, decide_eq_true_eq] at ok
  obtain ⟨hd, ht, hl, col, full⟩ := ok
  exact ⟨div_nonneg (by exact_mod_cast ht) (Nat.cast_nonneg _),
    div_nonneg (by exact_mod_cast hl) (Nat.cast_nonneg _),
    fun w j => physical_bound _ _ _ hd ht (col j) w,
    fun w => physical_bound _ _ _ hd hl full w⟩

run_cmd
  for ax in (← Lean.collectAxioms ``Frame.bounds) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in the tangent Gram certificate"

end QatlibOpenQuestions.MUB6.TangentGram
