module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoM12Transport

/-!
# Certificate checker for successive 32-child Tao refinements

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false

namespace QatlibOpenQuestions.MUB6.TaoRefined

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

/-- IDs are packed in the original radix. Parent and retained tables preserve the published order. -/
structure Level where
  m : Nat
  parents : Nat
  kept : Nat
  profiles : Nat
  parentCode : Nat → Nat
  keptCode : Nat → Nat
  profileCode : Nat → Nat

def component (m v : Nat) (i : Fin 5) : Nat := (v / m^(4-i.val)) % m

/-- Invert the publisher's enumeration: the parent is position/32 and the child has five binary digits. -/
def originalDigit (s : Level) (position : Nat) (i : Fin 5) : Nat :=
  2 * component (s.m/2) (s.parentCode (position/32)) i + component 2 (position%32) i

def originalCode (s : Level) (n : Nat) : Nat :=
  ∑ i : Fin 5, originalDigit s n i * s.m^(4-i.val)

def profileDigit (s : Level) (j : Nat) : Fin 5 → Nat := component s.m (s.profileCode j)

def col (r : Nat) : Fin 6 := Fin.ofNat 6 ((r >>> 2) % 8)
def key (r : Nat) : Nat := (r >>> 5) % 16384
def order (r : Nat) : Fin 5 ≃ Fin 5 := TaoM12.permutation (Fin.ofNat 120 ((r >>> 19) % 128))
def conjugate (r : Nat) : Bool := r.testBit 26

/-- These are the five integer equalities of TaoBoxes.Matches at the original refinement level. -/
def OriginalMatch (s : Level) (n j : Nat) (c : Fin 6)
    (p : Fin 5 ≃ Fin 5) (neg : Bool) (wind : Fin 5 → ℤ) : Prop :=
  ∀ i, 3*(2*(originalDigit s n (p i) : ℤ)+1)-2*(s.m:ℤ)*TaoM12.sourceExponent c (p i) =
    (if neg then -1 else 1) * (3*(2*(profileDigit s j i : ℤ)+1)) + 6*(s.m:ℤ)*wind i

def residual (s : Level) (n r : Nat) (i : Fin 5) : ℤ :=
  let k := order r i
  3*(2*(originalDigit s n k : ℤ)+1) - 2*(s.m : ℤ)*TaoM12.sourceExponent (col r) k -
    (if conjugate r then -1 else 1)*(3*(2*(profileDigit s (key r) i : ℤ)+1))

def winding (s : Level) (n r : Nat) (i : Fin 5) : ℤ :=
  residual s n r i / (6*(s.m : ℤ))

def coordinateOK (s : Level) (n r i : Nat) : Bool :=
  residual s n r (Fin.ofNat 5 i) % (6*(s.m : ℤ)) == 0

def checkEntry (s : Level) (n r : Nat) : Bool :=
  if r%4 = 1 then (decide (r/4 < s.kept)) && (s.keptCode (r/4) == originalCode s n)
  else if r%4 = 2 then (decide (key r < s.profiles)) && checkRange 0 (coordinateOK s n r) 5
  else false

private theorem matched (s : Level) (n r : Nat)
    (h : checkRange 0 (coordinateOK s n r) 5 = true) :
    OriginalMatch s n (key r) (col r) (order r) (conjugate r) (winding s n r) := by
  intro i
  have hv := checked_at 0 (coordinateOK s n r) (len := 5) h i.val (Nat.zero_le _) (by omega)
  have idx : Fin.ofNat 5 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hz : residual s n r i % (6*(s.m : ℤ)) = 0 := by simpa [coordinateOK, idx] using hv
  have he := Int.emod_add_mul_ediv (residual s n r i) (6*(s.m : ℤ))
  rw [hz, zero_add] at he
  change _ = _ + (6*(s.m : ℤ))*(residual s n r i / (6*(s.m : ℤ)))
  rw [he]
  unfold residual
  dsimp only
  omega

/-- Retain the exact selected column, profile, coordinate permutation, sign and windings from the record. -/
theorem match_of_record {s : Level} {n r : Nat} (tag : r%4 = 2)
    (checked : checkEntry s n r = true) :
    key r < s.profiles ∧ OriginalMatch s n (key r) (col r) (order r) (conjugate r) (winding s n r) := by
  have different : r%4 ≠ 1 := by omega
  have h : key r < s.profiles ∧ checkRange 0 (coordinateOK s n r) 5 = true := by
    simpa [checkEntry, different, tag] using checked
  exact ⟨h.1, matched s n r h.2⟩

def Classified (s : Level) (n : Nat) : Prop :=
  (∃ k, k < s.kept ∧ s.keptCode k = originalCode s n) ∨
    ∃ j, j < s.profiles ∧ ∃ c : Fin 6, ∃ p : Fin 5 ≃ Fin 5, ∃ neg : Bool, ∃ w : Fin 5 → ℤ,
      OriginalMatch s n j c p neg w

theorem classified_of_checked {s : Level} {n r : Nat} (h : checkEntry s n r = true) : Classified s n := by
  by_cases h1 : r%4 = 1
  · exact Or.inl ⟨r/4, by simpa [checkEntry, h1] using h⟩
  by_cases h2 : r%4 = 2
  · have hb : key r < s.profiles ∧ checkRange 0 (coordinateOK s n r) 5 = true := by
      simpa [checkEntry, h1, h2] using h
    exact Or.inr ⟨key r, hb.1, _, _, _, _, matched s n r hb.2⟩
  · simp [checkEntry, h1, h2] at h

end QatlibOpenQuestions.MUB6.TaoRefined
