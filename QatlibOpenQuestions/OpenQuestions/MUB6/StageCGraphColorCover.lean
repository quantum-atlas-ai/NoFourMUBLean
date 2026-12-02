module

public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Nat.Bitwise

/-!
# Five independent sets covering a cross-neighborhood

oq_supports: mub6

The rows encode the published orthogonality and unbiasedness graphs on a
finite set of labels. A single vertex of one proposed basis suffices to
exclude the second basis.
-/

@[expose] public section

namespace QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

/-- Finite-row Boolean verification without constructing a list of vertices. -/
def checkRange (start : Nat) (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | len + 1 => checkRange start p len && p (start + len)

/-- Every index in a verified subrange satisfies the predicate. -/
theorem checked_at (start : Nat) (p : Nat → Bool) {len : Nat} (h : checkRange start p len = true)
    (i : Nat) (hlo : start ≤ i) (hhi : i < start + len) : p i = true := by
  induction len with
  | zero => omega
  | succ len ih =>
    have pair := Bool.and_eq_true_iff.mp h
    by_cases last : i = start + len
    · simpa [last] using pair.2
    · exact ih pair.1 (by omega)

/-- Adjacent verified intervals give the certificate for their concatenation. -/
theorem checkRange_append (s : Nat) (p : Nat → Bool) (a b : Nat) :
    checkRange s p (a+b) = (checkRange s p a && checkRange (s+a) p b) := by
  induction b with
  | zero => simp [checkRange]
  | succ b ih =>
    change (checkRange s p (a+b) && p (s+(a+b))) =
      (checkRange s p a && (checkRange (s+a) p b && p ((s+a)+b)))
    rw [ih, Nat.add_assoc, Bool.and_assoc]

/-- Join two positive Boolean checks without re-evaluating either interval. -/
theorem checked_append (s : Nat) (p : Nat → Bool) (a b : Nat)
    (ha : checkRange s p a = true) (hb : checkRange (s+a) p b = true) :
    checkRange s p (a+b) = true := by
  rw [checkRange_append, ha, hb]; rfl

/-- Five color masks may overlap. Their union must contain the complete cross-neighborhood. -/
def joinFive (m : Fin 5 → Nat) : Nat :=
  m 0 ||| (m 1 ||| (m 2 ||| (m 3 ||| m 4)))

/-- A point of the covered mask belongs to at least one of the five classes. -/
theorem member_of_cover (m : Fin 5 → Nat) (u j : Nat) (h : (u ||| joinFive m) = joinFive m)
    (hj : u.testBit j = true) : ∃ k : Fin 5, (m k).testBit j = true := by
  have hh := congrArg (fun x : Nat => x.testBit j) h
  have hj' : (joinFive m).testBit j = true := by simpa [hj] using hh.symm
  simp only [joinFive, Nat.testBit_or, Bool.or_eq_true] at hj'
  rcases hj' with h | h | h | h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩
  · exact ⟨3, h⟩
  · exact ⟨4, h⟩

/-- No clique indexed by more than five points occurs in any covered cross-neighborhood. -/
theorem no_clique_in_neighborhood {n k : Nat} (o u : Fin n → Nat) (m : Fin k → Nat)
    (cs : Fin n → Fin 5 → Fin k)
    (hi : ∀ t v, (m t).testBit v.val = true → (o v &&& m t) = 0)
    (hc : ∀ v, (u v ||| joinFive (fun q => m (cs v q))) = joinFive (fun q => m (cs v q)))
    {ι : Type*} [Fintype ι] (hι : 5 < Fintype.card ι) (v : Fin n) (B : ι → Fin n)
    (hU : ∀ i, (u v).testBit (B i).val = true) :
    ¬ (∀ i j, i ≠ j → (o (B i)).testBit (B j).val = true) := by
  intro hO
  choose f hf using fun i => member_of_cover (fun q => m (cs v q)) (u v) (B i).val (hc v) (hU i)
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa using hι)
  have h1 := hi (cs v (f i)) (B i) (hf i)
  have h2 := hf j
  rw [← heq] at h2
  have hz := congrArg (fun x : Nat => x.testBit (B j).val) h1
  simp [hO i j hne, h2] at hz

end QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover
