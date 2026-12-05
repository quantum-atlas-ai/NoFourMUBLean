module

public import QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Lean.Util.CollectAxioms

/-!
# Integer verification of the Gram identities on published caps

oq_supports: mub6
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer

open Finset

/-- A common denominator and integer numerators for a homogeneous Gram certificate. -/
structure IntegerGram where
  den : ℤ
  map : Fin 4 → Fin 5 → ℤ
  rows : Fin 5 → Fin 5 → ℤ
  pivots : Fin 5 → ℤ
  normal : Fin 5 → ℤ
  capWeight : ℤ
  sphereWeight : ℤ
  bound : ℤ

/-- Evaluate an integer coefficient at the common denominator. -/
def IntegerGram.coeff (c : IntegerGram) (n : ℤ) : ℚ := (n : ℚ) / (c.den : ℚ)

/-- The integer identity obtained by clearing twice the cube of the denominator. -/
def IntegerGram.contained (c : IntegerGram) : Prop :=
  0 < c.den ∧ (∀ n, 0 ≤ c.pivots n) ∧ 0 ≤ c.capWeight ∧ c.bound < c.den ∧
  ∀ i j : Fin 5,
    2 * c.den * (∑ r, c.map r i * c.map r j) +
      2 * (∑ n, c.pivots n * (c.rows n i * c.rows n j)) +
      c.den * c.capWeight * (c.normal i * axis j + axis i * c.normal j) =
    2 * c.den^2 * (c.sphereWeight * (if i = j then 1 else 0) +
      (c.bound - 2 * c.sphereWeight) * (axis i * axis j))

instance (c : IntegerGram) : Decidable c.contained := by
  unfold IntegerGram.contained
  infer_instance

private theorem cast_axis (i : Fin 5) : (((axis i : ℤ) : ℚ)) = axis i := by
  unfold axis
  split <;> norm_num

/-- Integer verification implies the original rational cap certificate. -/
theorem IntegerGram.gram (c : IntegerGram) (hc : c.contained) :
    GramCheck (fun r i => c.coeff (c.map r i)) (fun n i => c.coeff (c.rows n i))
      (fun n => c.coeff (c.pivots n)) (fun i => c.coeff (c.normal i))
      (c.coeff c.capWeight) (c.coeff c.sphereWeight) (c.coeff c.bound) := by
  obtain ⟨hd, hp, hm, hs, eq⟩ := hc
  have hd' : 0 < (c.den : ℚ) := by exact_mod_cast hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    have h := congrArg (fun z : ℤ => (z : ℚ)) (eq i j)
    push_cast [Int.cast_ite, cast_axis] at h
    simp only [IntegerGram.coeff, div_mul_div_comm, ← Finset.sum_div]
    field_simp [ne_of_gt hd']
    simp only [mul_assoc] at h ⊢
    linear_combination h
  · intro n
    exact div_nonneg (by exact_mod_cast hp n) hd'.le
  · exact div_nonneg (by exact_mod_cast hm) hd'.le
  · exact (div_lt_iff₀ hd').mpr (by simpa only [one_mul] using (show (c.bound : ℚ) < (c.den : ℚ) by exact_mod_cast hs))

#print axioms IntegerGram.gram
run_cmd do
  for ax in ← Lean.collectAxioms ``IntegerGram.gram do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
