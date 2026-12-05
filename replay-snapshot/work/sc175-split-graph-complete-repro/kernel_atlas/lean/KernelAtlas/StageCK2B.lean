import KernelAtlas.StageCFromChecks
import KernelAtlas.CliqueB

/-!
# Stage C with the bitset clique search (`CliqueB.lean`)

`stageCK2B` is `stageCK2` with the clique step taken as the statement `NoTwoCliques` itself, so that it can come
from the chunked bitset search: `noTwo_of_pairs` splits the search by the two smallest elements `j < j₂` of the
first clique, flattened to `p = j·n + j₂` so that consecutive ranges of `p` are separate kernel decisions
(`allNat_of_ranges`).
-/

open Hadamard6 NoFourMUBs.StageC

namespace NoFourMUBs.KernelAtlas

/-- The pair `(p / n, p % n)` is not an increasing pair, or the search below it fails. -/
def pairOK (rowT : ℕ → ℕ × ℕ) (n p : ℕ) : Bool :=
  !(decide (p / n < p % n)) || !(br2T rowT n (p / n) (p % n))

theorem noTwo_of_pairs (rowT : ℕ → ℕ × ℕ) (n : ℕ) (h : allNat (n * n) (pairOK rowT n) = true) :
    NoTwoCliques (fun b c : Fin n => OT rowT b c) (fun b c : Fin n => UT rowT b c) := by
  refine noTwo_of_chunks rowT n fun j hj => Or.inr fun j₂ hj₂ hjj => ?_
  have hp : j * n + j₂ < n * n := by nlinarith
  have := (allNat_iff.mp h) (j * n + j₂) hp
  have hd : (j * n + j₂) / n = j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj₂, Nat.zero_add]
  have hm : (j * n + j₂) % n = j₂ := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj₂]
  simp only [pairOK, hd, hm, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at this
  rcases this with h1 | h1
  · omega
  · exact h1

end NoFourMUBs.KernelAtlas
