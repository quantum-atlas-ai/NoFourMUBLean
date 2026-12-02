module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoM12TransportData
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Exact transport of original five-dimensional Tao M=12 boxes

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false

namespace QatlibOpenQuestions.MUB6.TaoM12

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

/-- Big-endian base-12 digits in the original five-coordinate order. -/
def inputDigit (n : Nat) (i : Fin 5) : Nat := n/(12^(4-i.val)) % 12

/-- The parent ID in the published M=6 grid. -/
def parentId (n : Nat) : Nat := ∑ i : Fin 5, inputDigit n i / 2 * 6^(4-i.val)

/-- Original M=6 survivor bit, in a 64-bit chunk of the exact parent table. -/
def survivingParent (n : Nat) : Bool :=
  let v := parentId n
  (lookup parentWords (v/64)).testBit (v%64)

/-- The original ID at a specified position in the actual M=12 retained array. -/
def retainedId (i : Fin 24240) : Nat := unpack retainedWords 18 i.val

/-- The canonical profile number uses the source's ascending packed-key order. -/
def profileId (i : Fin 747) : Nat := unpack profileWords 18 i.val

/-- Five sorted or conjugated digits of that actual profile. -/
def profileDigit (j : Fin 747) : Fin 5 → Nat := inputDigit (profileId j)

/-- Entry of the original 5 by 6 exponent table of the Tao matrix. -/
def sourceExponent (c : Fin 6) (i : Fin 5) : ℤ := (((lookup columnWords c.val >>> (2*i.val)) % 4 : Nat) : ℤ)

def readPerm (t : Array (Array Nat)) (k : Fin 120) (i : Fin 5) : Fin 5 :=
  Fin.ofNat 5 ((unpack t 15 k.val >>> (3*i.val)) % 8)

theorem permutationLaws : ∀ k : Fin 120, ∀ i : Fin 5,
    readPerm inverseWords k (readPerm forwardWords k i) = i ∧
    readPerm forwardWords k (readPerm inverseWords k i) = i := by decide +kernel

/-- Actual elements of the symmetric group, with both inverse laws proved for all 120 codes. -/
def permutation (k : Fin 120) : Fin 5 ≃ Fin 5 :=
  ⟨readPerm forwardWords k, readPerm inverseWords k,
    fun i => (permutationLaws k i).1, fun i => (permutationLaws k i).2⟩

def column (r : Nat) := Fin.ofNat 6 ((r >>> 2) % 8)
def profile (r : Nat) := Fin.ofNat 747 ((r >>> 5) % 1024)
def permIndex (r : Nat) := Fin.ofNat 120 ((r >>> 15) % 128)
def negative (r : Nat) : Bool := r.testBit 22

/-- The original integer condition in the upstream-facing TaoBoxes.Matches contract at M=12. -/
def OriginalMatch (n : Nat) (c : Fin 6) (j : Fin 747)
    (p : Fin 5 ≃ Fin 5) (neg : Bool) (w : Fin 5 → ℤ) : Prop :=
  ∀ i, 3*(2*(inputDigit n (p i) : ℤ)+1) - 2*(12:ℤ)*sourceExponent c (p i) =
    (if neg then -1 else 1) * (3*(2*(profileDigit j i : ℤ)+1)) + 6*(12:ℤ)*w i

def residual (n r : Nat) (i : Fin 5) : ℤ :=
  let j := permutation (permIndex r) i
  3*(2*(inputDigit n j : ℤ)+1) - 2*(12:ℤ)*sourceExponent (column r) j -
    (if negative r then -1 else 1)*(3*(2*(profileDigit (profile r) i : ℤ)+1))

/-- The exact integer windings are extracted by Euclidean division by 72. -/
def winding (n r : Nat) (i : Fin 5) : ℤ := residual n r i / 72

def coordinateOK (n r t : Nat) : Bool := residual n r (Fin.ofNat 5 t) % 72 == 0

/-- The source tags distinguish an absent parent, exact retained slot, and rejected original. -/
def checkEntry (n r : Nat) : Bool :=
  if r % 4 = 0 then !(survivingParent n)
  else if r % 4 = 1 then retainedId (Fin.ofNat 24240 (r/4)) == n
  else if r % 4 = 2 then checkRange 0 (coordinateOK n r) 5
  else false

private theorem witness_match (n r : Nat) (h : checkRange 0 (coordinateOK n r) 5 = true) :
    OriginalMatch n (column r) (profile r) (permutation (permIndex r)) (negative r) (winding n r) := by
  intro i
  have hv := checked_at 0 (coordinateOK n r) (len := 5) h i.val (Nat.zero_le _) (by omega)
  have idx : Fin.ofNat 5 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hz : residual n r i % 72 = 0 := by simpa [coordinateOK, idx] using hv
  have he := Int.emod_add_mul_ediv (residual n r i) 72
  rw [hz, zero_add] at he
  change _ = _ + 72 * (residual n r i / 72)
  rw [he]
  unfold residual
  dsimp only
  omega

/-- A checked entry with a surviving parent is its exact retained array slot or a genuine
    column, profile, permutation, sign and integer winding satisfying all five equalities. -/
theorem classified_of_checked {n record : Nat} (hp : survivingParent n = true)
    (hc : checkEntry n record = true) :
    (∃ k : Fin 24240, retainedId k = n) ∨
      ∃ j : Fin 747, ∃ c : Fin 6, ∃ p : Fin 5 ≃ Fin 5, ∃ neg : Bool, ∃ w : Fin 5 → ℤ,
        OriginalMatch n c j p neg w := by
  by_cases h0 : record % 4 = 0
  · simp [checkEntry, h0, hp] at hc
  by_cases h1 : record % 4 = 1
  · exact Or.inl ⟨Fin.ofNat 24240 (record/4), by simpa [checkEntry, h0, h1] using hc⟩
  by_cases h2 : record % 4 = 2
  · exact Or.inr ⟨_, _, _, _, _, witness_match n record (by simpa [checkEntry, h0, h1, h2] using hc)⟩
  · simp [checkEntry, h0, h1, h2] at hc

end QatlibOpenQuestions.MUB6.TaoM12
