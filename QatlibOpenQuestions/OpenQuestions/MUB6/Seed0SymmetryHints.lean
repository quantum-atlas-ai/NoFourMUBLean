module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SupportHints

/-!
# Sparse positive-bit proofs of symmetry for the original cross table
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000
set_option exponentiation.threshold 1024
namespace QatlibOpenQuestions.MUB6.Seed0Support

def hintSymmetry (u : Nat → Nat) (a m xs : Nat) : Bool := decide (
  m = readRow rawU a ∧ m < (1 <<< 741) ∧
  StageCRankCover.checkIndices (fun b => (u b).testBit a) 741 m xs = true)

theorem symmetry_of_hint {u : Nat → Nat} (repr : Represents u rawU)
    (a m xs : Nat) (h : hintSymmetry u a m xs = true) : checkSym a = true := by
  obtain ⟨eqn,lim,ok⟩ := of_decide_eq_true h
  rw [Nat.one_shiftLeft] at lim
  unfold checkSym
  rw [← eqn]
  apply StageCRankCover.checkSetBits_of_all _ _ _ lim
  intro v hit
  have hv := StageCRankCover.checked_index _ 741 m xs v ok hit
  have index_lt : v < 741 := by
    by_contra! h
    exact (Nat.not_le_of_gt lim) ((Nat.pow_le_pow_of_le (by decide : (1:Nat)<2) h).trans
      (Nat.ge_two_pow_of_testBit hit))
  have same : u v = readRow rawU v := repr ⟨v,index_lt⟩
  rw [← same]
  exact hv

end QatlibOpenQuestions.MUB6.Seed0Support
