module

public import QatlibOpenQuestions.OpenQuestions.MUB6.StageCPackedColumns
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.NormNum

/-! Count one marker per radix digit with a mask and a single modulus.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.StageCPackedColumns

/-- One low bit per radix digit. -/
def ones : ℕ → ℕ
  | 0 => 0
  | n+1 => radix * ones n + 1

/-- Extract the markers before reducing modulo radix minus one. -/
def fastCount (n w : ℕ) : ℕ := ((w >>> 62) &&& ones n) % (radix-1)

private theorem count_le (n w : ℕ) : count n w ≤ n := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    have h := ih (w >>> 64)
    cases hbit : w.testBit 62 <;> simp [count,hbit] <;> omega

private theorem masked_step (n w : ℕ) :
    ((w >>> 62) &&& ones (n+1)) =
      (w.testBit 62).toNat + radix * (((w >>> 64) >>> 62) &&& ones n) := by
  let z := w >>> 62
  have md : ones (n+1) % radix = 1 := by simp only [ones]; norm_num [radix, Nat.add_mod]
  have dv : ones (n+1) / radix = ones n := by
    rw [ones, Nat.mul_add_div (by decide : 0 < radix), show 1/radix = 0 by decide, Nat.add_zero]
  have bit : ((z % radix) &&& 2^0) = (w.testBit 62).toNat := by
    rw [Nat.and_two_pow]
    simp [z,radix]
  have shift : z / radix = (w >>> 64) >>> 62 := by
    rw [← Nat.shiftRight_eq_div_pow]
    simp only [z, ← Nat.shiftRight_add]
  calc
    _ = ((z &&& ones (n+1)) % radix) + radix*((z &&& ones (n+1))/radix) :=
      (Nat.mod_add_div _ _).symm
    _ = _ := by
      rw [Nat.and_mod_two_pow, Nat.and_div_two_pow,md,dv,shift]
      exact congrArg (fun v => v + radix * (((w >>> 64) >>> 62) &&& ones n)) bit

private theorem mod_step (b v : ℕ) (hb : b < radix-1) :
    (b+radix*v)%(radix-1) = (b+v%(radix-1))%(radix-1) := by
  rw [Nat.add_mod (b) (radix*v), Nat.mod_eq_of_lt hb, Nat.mul_mod,
    show radix % (radix-1) = 1 by decide, Nat.one_mul, Nat.mod_mod]

/-- The compact integer formula counts precisely the 64-spaced markers, including empty batches. -/
theorem fast_eq (n w : ℕ) (hn : n < radix-1) : fastCount n w = count n w := by
  induction n generalizing w with
  | zero => simp [fastCount,ones,count]
  | succ n ih =>
    have next := ih (w >>> 64) (by omega)
    have bound := count_le n (w >>> 64)
    unfold fastCount at next ⊢
    have hbit_bound : (w.testBit 62).toNat ≤ 1 := by cases w.testBit 62 <;> decide
    have ht : (w.testBit 62).toNat + count n (w >>> 64) < radix-1 := by omega
    rw [masked_step, mod_step _ _ (by cases w.testBit 62 <;> decide), next, Nat.mod_eq_of_lt ht]
    cases hbit : w.testBit 62 <;> simp [count,hbit]

end QatlibOpenQuestions.MUB6.StageCPackedColumns
