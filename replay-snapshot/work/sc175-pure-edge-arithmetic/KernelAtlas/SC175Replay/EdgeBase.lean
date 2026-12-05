import KernelAtlas.SC175Replay.Numerics
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sum
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
set_option warningAsError true

local notation "I6" => Sum (Fin 3) (Fin 3)

namespace NoFourMUBs.KernelAtlas

noncomputable section

def m1 : I6 := .inl 1

def m2 : I6 := .inl 2

def m3 : I6 := .inr 0

def m4 : I6 := .inr 1

def m5 : I6 := .inr 2

def sumAcc (W0 : V12) (t1 t2 t3 t4 t5 : CT) : V12 :=
  ((((W0.add t1.v).add t2.v).add t3.v).add t4.v).add t5.v

structure ParQ where
  pihi : ℚ
  s6lo : ℚ
  s6hi : ℚ
  i6hi : ℚ
  x29hi : ℚ
  rbar : ℚ
  rFbar : ℚ
  Kbar : ℚ
  E : ℚ
  eps1 : ℚ

structure TParQ where
  DT : ℕ
  rHbar : ℚ
  nbar : ℚ
  tcol : ℚ

def zv (a : ZP) : ℤ := (a.1 : ℤ) - a.2

def rdiv (x : ℤ) (p : ℕ) : ℤ := (x + 2 ^ (p - 1)) / 2 ^ p

def gmul (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

def allNat (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (motive := fun _ => Bool) true (fun k r => f k && r) n

def allI6 (f : I6 → Bool) : Bool :=
  f (.inl 0) && f (.inl 1) && f (.inl 2) && f (.inr 0) && f (.inr 1) && f (.inr 2)

structure Tab where
  /-- precision `p` (`Z = 2^p`) and Taylor order `n` -/
  p : ℕ
  nT : ℕ
  EUL : List (ℤ × ℤ)
  /-- `EPL[j][i]`, rows `j`, columns `i` in `idx` order -/
  EPL : List (List (ℤ × ℤ))
  /-- the Record centre (radians) in the same layout -/
  PqL : List (List ℚ)
  epsU : ℚ
  epsP : ℚ

def Tab.eu (t : Tab) (k : ℕ) : ℤ × ℤ := t.EUL.getD k (0, 0)

def Tab.ep (t : Tab) (j i : I6) : ℤ × ℤ := (t.EPL.getD (idx j) []).getD (idx i) (0, 0)

def Tab.pq (t : Tab) (j i : I6) : ℚ := (t.PqL.getD (idx j) []).getD (idx i) 0

def colB (p boff : ℕ) (eu ep : ℤ × ℤ) (re im : ℕ) : Bool :=
  decide ((re : ℤ) = rdiv (gmul eu ep).1 p + boff) && decide ((im : ℤ) = rdiv (gmul eu ep).2 p + boff)

def nodeB (t : Tab) (boff : ℕ) (m : I6) (k : ℕ) (v : V12) : Bool :=
  Nat.blt k 192 && allI6 fun i => colB t.p boff (t.eu k) (t.ep m i) (v.re i) (v.im i)

theorem allNat_spec {n : ℕ} {f : ℕ → Bool} (h : allNat n f = true) : ∀ k < n, f k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    have h' : (f n && allNat n f) = true := h
    rw [Bool.and_eq_true] at h'
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact ih h'.2 k hk
    · exact h'.1

def dIdx (a b : ℕ) : ℕ := (a + 192 - b) % 192

def gadd (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 + w.1, z.2 + w.2)

def zsum (tb : Tab) (A B : Lab) : ℤ × ℤ :=
  gadd (gadd (gadd (gadd (gadd (tb.eu 0) (tb.eu (dIdx A.w1 B.w1))) (tb.eu (dIdx A.w2 B.w2)))
    (tb.eu (dIdx A.w3 B.w3))) (tb.eu (dIdx A.w4 B.w4))) (tb.eu (dIdx A.w5 B.w5))

def znorm2 (z : ℤ × ℤ) : ℤ := z.1 * z.1 + z.2 * z.2

def edgeC (tb : Tab) (pq : ParQ) (A B : Lab) : ℚ :=
  2 * pq.pihi * pq.s6hi * (((A.sn : ℚ) + B.sn) / 2 ^ 30) + 6 * tb.epsU

def edgeOB (tb : Tab) (pq : ParQ) (A B : Lab) : Bool :=
  decide ((edgeC tb pq A B * 2 ^ tb.p) ^ 2 < (znorm2 (zsum tb A B) : ℚ))

def edgeUB (tb : Tab) (pq : ParQ) (A B : Lab) : Bool :=
  decide (((pq.s6hi + edgeC tb pq A B) * 2 ^ tb.p) ^ 2 < (znorm2 (zsum tb A B) : ℚ)) ||
    decide (0 < pq.s6lo - edgeC tb pq A B ∧
      (znorm2 (zsum tb A B) : ℚ) < ((pq.s6lo - edgeC tb pq A B) * 2 ^ tb.p) ^ 2)

def labD : Lab := ⟨0, 0, 0, 0, 0, 0⟩

end
end NoFourMUBs.KernelAtlas
