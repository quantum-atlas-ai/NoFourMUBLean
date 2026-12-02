module

public import QatlibOpenQuestions.OpenQuestions.MUB6.StageCRankCover
import Lean.Util.CollectAxioms

/-!
# Certified positive-index lists for independence and symmetry of the Stage C graph
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.StageCRankCover

/-- Low ten-bit fields encode an index plus one. The final equality catches
any set bit for which the generator supplied no successful test. -/
def checkIndices (p : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, m, _ => m == 0
  | k+1, m, xs => if xs = 0 then m == 0 else
    let v := xs % 1024 - 1
    p v && checkIndices p k (m ^^^ (1 <<< v)) (xs >>> 10)

theorem checked_index (p : Nat → Bool) (k m xs v : Nat) (h : checkIndices p k m xs = true)
    (bit : m.testBit v = true) : p v = true := by
  induction k generalizing m xs with
  | zero =>
    have hz : m = 0 := of_decide_eq_true h
    simp [hz] at bit
  | succ k ih =>
    by_cases hx : xs = 0
    · have hz : m = 0 := by simpa [checkIndices, hx] using h
      simp [hz] at bit
    · simp only [checkIndices, hx, ↓reduceIte, Bool.and_eq_true_iff] at h
      by_cases heq : xs % 1024 - 1 = v
      · simpa only [heq] using h.1
      · apply ih _ _ h.2
        simp [Nat.testBit_xor, Nat.one_shiftLeft, bit, heq]

/-- A semantic proof for every set bit suffices for the original highest-bit
checker whenever its declared bit width covers the mask. -/
theorem checkSetBits_of_all (p : Nat → Bool) (fuel m : Nat) (bound : m < 2^fuel)
    (all : ∀ v, m.testBit v = true → p v = true) : checkSetBits p fuel m = true := by
  induction fuel generalizing m with
  | zero =>
    have eqn : m = 0 := by simpa using bound
    simp [checkSetBits, eqn]
  | succ k ih =>
    by_cases z : m = 0
    · simp [checkSetBits,z]
    have top : m.log2 ≤ k := by have := (Nat.log2_lt z).mpr bound; omega
    have hit := Nat.testBit_log2 z
    have next : m ^^^ (2^m.log2) < 2^k := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      by_cases h : m.log2 = i
      · rw [← h]
        simp [Nat.testBit_xor, hit]
      · have pow : m < 2^i := (Nat.log2_lt z).mp (by omega)
        simp [Nat.testBit_xor, Nat.testBit_lt_two_pow pow, h]
    simp only [checkSetBits,z,↓reduceIte, Bool.and_eq_true_iff]
    refine ⟨all _ hit, ih _ next ?_⟩
    intro v hv
    apply all
    by_cases h : m.log2 = v
    · simpa only [← h] using hit
    · simpa [Nat.testBit_xor, h] using hv

run_cmd do
  for n in [``checked_index, ``checkSetBits_of_all] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.StageCRankCover
