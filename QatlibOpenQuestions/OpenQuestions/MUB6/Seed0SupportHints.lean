module

public import QatlibOpenQuestions.OpenQuestions.MUB6.StageCRankHints
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SupportGraphLogic

/-!
# Source-compatible sparse witnesses for the seed-0 support graph
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000
set_option exponentiation.threshold 1024
namespace QatlibOpenQuestions.MUB6.Seed0Support

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

abbrev Represents (f : Nat → Nat) (source : Array (Array Nat)) : Prop :=
  ∀ v : Fin 741, f v.val = readRow source v.val

def hintMask (o : Nat → Nat) (t m xs : Nat) : Bool := decide (
  m = readRow rawMasks t ∧ m < (1 <<< 741) ∧
  StageCRankCover.checkIndices (fun v => (o v &&& m) == 0) 741 m xs = true)

private theorem index_lt {m v : Nat} (lim : m < 2^741) (hit : m.testBit v = true) : v < 741 := by
  by_contra! h
  have lower := Nat.pow_le_pow_of_le (by decide : (1:Nat) < 2) h
  exact (Nat.not_le_of_gt lim) (lower.trans (Nat.ge_two_pow_of_testBit hit))

theorem mask_of_hint {o : Nat → Nat} (repr : Represents o rawO)
    (t m xs : Nat) (h : hintMask o t m xs = true) : checkMask t = true := by
  obtain ⟨eqn,lim,ok⟩ := of_decide_eq_true h
  rw [Nat.one_shiftLeft] at lim
  unfold checkMask
  rw [← eqn]
  apply StageCRankCover.checkSetBits_of_all _ _ _ lim
  intro v hit
  have hv := StageCRankCover.checked_index _ 741 m xs v ok hit
  change ((readRow rawO v &&& readRow rawMasks t) == 0) = true
  have same : o v = readRow rawO v := repr ⟨v,index_lt lim hit⟩
  rw [← eqn, ← same]
  exact hv

theorem range_implies {p q : Nat → Bool} (imp : ∀ i, p i = true → q i = true)
    (s n : Nat) (h : checkRange s p n = true) : checkRange s q n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨earlier,last⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨ih earlier,imp _ last⟩

end QatlibOpenQuestions.MUB6.Seed0Support
