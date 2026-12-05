import KernelAtlas.Pack
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Lemmas
import Lean.Elab.Command
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace NoFourMUBs.KernelAtlas.X.SC175.PackedSteps
open NoFourMUBs.KernelAtlas

/-- Splitting a fixed-width digit stream at position n preserves the high digits. -/
theorem unpack_add (w n m x : Nat) : unpackL w (n + m) x =
    unpackL w n x ++ unpackL w m (x / (2 ^ w) ^ n) := by
  induction n generalizing x with
  | zero => simp [unpackL]
  | succ n ih =>
    simp only [Nat.succ_add, unpackL, List.cons_append, ih, Nat.div_div_eq_div_mul,
      Nat.pow_succ, Nat.mul_comm (2^w) ((2^w)^n)]

/-- A multiple of the radix to the n-th power leaves the first n digits unchanged. -/
theorem low_digits (w n x h : Nat) :
    unpackL w n (x + (2^w)^n*h) = unpackL w n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have positive : 0 < 2^w := Nat.pow_pos (by decide)
    rw [Nat.pow_succ', Nat.mul_assoc]
    simp only [unpackL, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ positive, ih]

/-- Concatenating two packed numbers with a bounded low block concatenates their decoded lists. -/
theorem concat {w n m lo hi : Nat} {front back : List Nat}
    (small : lo < (2^w)^n) (digits : unpackL w n lo = front) (tail : unpackL w m hi = back) :
    unpackL w (n + m) (lo + (2^w)^n*hi) = front ++ back := by
  have positive : 0 < (2^w)^n := Nat.pow_pos (Nat.pow_pos (by decide))
  rw [unpack_add, low_digits, Nat.add_mul_div_left _ _ positive, Nat.div_eq_of_lt small,
      Nat.zero_add, digits, tail]

run_cmd do
  for decl in #[``unpack_add, ``low_digits, ``concat] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"
end NoFourMUBs.KernelAtlas.X.SC175.PackedSteps
