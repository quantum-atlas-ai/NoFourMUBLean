import KernelAtlas.Pack
import Init.Data.Nat.Div.Basic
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

/-- A certified prefix and the quotient for the next chunk compose to a proof of the original decoder. -/
theorem join {w n m x y : Nat} {front back : List Nat}
    (digits : unpackL w n x = front) (quotient : x / (2 ^ w) ^ n = y)
    (tail : unpackL w m y = back) : unpackL w (n + m) x = front ++ back := by
  rw [unpack_add, digits, quotient, tail]

run_cmd do
  for decl in #[``unpack_add, ``join] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"
end NoFourMUBs.KernelAtlas.X.SC175.PackedSteps
