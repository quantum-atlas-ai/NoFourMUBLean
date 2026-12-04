module

public import QatlibOpenQuestions.OpenQuestions.MUB6.StageCCyclicColumn
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Exact parallel band tests using radix-2⁶⁴ integer arithmetic
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace QatlibOpenQuestions.MUB6.StageCPackedColumns
open StageCCyclicColumn

/-- Each suffix occupies a full 64-bit digit in a nonnegative test word. -/
abbrev radix : ℕ := 2^64
/-- Bit 62 distinguishes the two sides of an integer threshold without carrying into the next digit. -/
abbrev mark : ℤ := 2^62
abbrev Pair := ℤ × ℤ
def energy (z : Pair) : ℤ := z.1*z.1 + z.2*z.2

private def packN {α : Type*} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | x::xs => radix * packN f xs + f x

/-- Signed radix evaluation; individual coefficient signs are unrestricted. -/
def packZ {α : Type*} (f : α → ℤ) : List α → ℤ
  | [] => 0
  | x::xs => (radix:ℤ) * packZ f xs + f x

/-- Suffix sufficient statistics for all squared moduli after adding the same prefix. -/
structure Moments where
  ones : ℤ
  re : ℤ
  im : ℤ
  normSq : ℤ

/-- Four integer sums computed just once for a list of suffixes. -/
def moments (xs : List Pair) : Moments := ⟨packZ (fun _ => 1) xs,
  packZ Prod.fst xs, packZ Prod.snd xs, packZ energy xs⟩

/-- One integer whose digits are the exact squared moduli of the completed sums. -/
def energies (p : Pair) (m : Moments) : ℤ :=
  energy p * m.ones + 2*p.1*m.re + 2*p.2*m.im + m.normSq

/-- The bit at 64*j+62 records strict rejection of suffix j in this column. -/
def word (b : Band) (p : Pair) (m : Moments) : ℕ :=
  let e := energies p m
  (e + (mark-1-b.high*b.high)*m.ones).toNat ||| ((mark-1+b.low*b.low)*m.ones - e).toNat

private theorem unpack_sign {α : Type*} (f : α → ℤ) (xs : List α) (h : ∀ x ∈ xs, 0 ≤ f x) :
    (packZ f xs).toNat = packN (fun x => (f x).toNat) xs := by
  suffices eq : ((packN (fun x => (f x).toNat) xs : ℕ) : ℤ) = packZ f xs by rw [←eq]; rfl
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [packN, packZ, Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg (h x (by simp))]
    rw [ih fun y hy => h y (by simp [hy])]

private theorem digit_bit {α : Type*} (f : α → ℕ) (xs : List α) (bound : ∀ x ∈ xs, f x < radix)
    (j : Fin xs.length) :
    (packN f xs).testBit (64*j.val+62) = (f (xs.get j)).testBit 62 := by
  induction xs with
  | nil => exact Fin.elim0 j
  | cons x xs ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [Fin.val_zero, Nat.mul_zero, Nat.zero_add, packN, List.get_cons_zero]
      simp only [Nat.testBit_two_pow_mul_add _ (bound x (by simp)), ite_eq_left (by decide : 62 < 64)]
    · have rest := ih (fun y hy => bound y (by simp [hy])) k
      simp only [packN, Fin.val_succ]
      rw [Nat.testBit_two_pow_mul_add _ (bound x (by simp)), ite_eq_right (by omega)]
      rw [show 64*(k.val+1)+62-64 = 64*k.val+62 by omega]
      exact rest

private theorem folded (p : Pair) (xs : List Pair) :
    energies p (moments xs) = packZ (fun s => energy (p+s)) xs := by
  induction xs with
  | nil => simp [energies,moments,packZ]
  | cons s xs ih =>
    simp only [energies,moments] at ih ⊢
    simp only [packZ]
    rw [←ih]
    simp only [energy, Prod.fst_add, Prod.snd_add]
    ring

private theorem affine (f : Pair → ℤ) (a d : ℤ) (xs : List Pair) :
    a * packZ f xs + d * (moments xs).ones = packZ (fun s => a*f s+d) xs := by
  induction xs with
  | nil => simp [moments,packZ]
  | cons s xs ih =>
    simp only [moments] at ih ⊢
    simp only [packZ, ←ih]
    ring

private theorem threshold (z : ℤ) (lo : 0 ≤ z) (hi : z < 2*mark) :
    z.toNat.testBit 62 = decide (mark ≤ z) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  congr 1
  have h := Int.toNat_of_nonneg lo
  norm_num [mark] at hi ⊢
  omega

private theorem lane {α : Type*} (xs : List α) (f : α → ℤ) (h : ∀ s ∈ xs, 0 ≤ f s ∧ f s < 2*mark)
    (j : Fin xs.length) :
    (packZ f xs).toNat.testBit (64*j.val+62) = decide (mark ≤ f (xs.get j)) := by
  rw [unpack_sign _ _ (fun s hs => (h s hs).1), digit_bit]
  · exact threshold _ (h _ (List.get_mem ..)).1 (h _ (List.get_mem ..)).2
  · intro s hs
    obtain ⟨_,hh⟩ := h s hs
    norm_num [radix,mark] at hh ⊢
    omega

/-- Every flagged bit is exactly the ordinary integer band comparison at that suffix. -/
theorem word_bit (b : Band) (p : Pair) (xs : List Pair)
    (low : b.low*b.low < mark) (high : b.high*b.high < mark)
    (bound : ∀ s ∈ xs, energy (p+s) < mark) (j : Fin xs.length) :
    (word b p (moments xs)).testBit (64*j.val+62) = b.miss (p + xs.get j) := by
  let f := fun s => energy (p+s)
  have pos (s : Pair) : 0 ≤ f s := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hp := mul_self_nonneg b.high
  have lp := mul_self_nonneg b.low
  have above : energies p (moments xs) + (mark-1-b.high*b.high)*(moments xs).ones =
      packZ (fun s => 1*f s+(mark-1-b.high*b.high)) xs := by simpa [f,folded] using affine f 1 _ xs
  have below : (mark-1+b.low*b.low)*(moments xs).ones - energies p (moments xs) =
      packZ (fun s => -1*f s+(mark-1+b.low*b.low)) xs := by
    rw [←affine,folded]; dsimp [f]; ring
  simp only [word, Nat.testBit_or, above, below]
  rw [lane, lane]
  · have hi' : (mark ≤ 1*f (xs.get j) + (mark-1-b.high*b.high)) ↔ b.high*b.high < f (xs.get j) := by
      simp only [one_mul]; omega
    have lo' : (mark ≤ -1*f (xs.get j) + (mark-1+b.low*b.low)) ↔ f (xs.get j) < b.low*b.low := by
      simp only [neg_one_mul]; omega
    change (decide _ || decide _) = decide (f (xs.get j) < b.low*b.low ∨ b.high*b.high < f (xs.get j))
    simp only [hi', lo', Bool.decide_or]
    exact Bool.or_comm ..
  · intro s hs
    have hh : f s < mark := bound s hs
    have nn := pos s
    simp only [neg_one_mul]
    omega
  · intro s hs
    have hh : f s < mark := bound s hs
    have nn := pos s
    simp only [one_mul]
    omega

/-- Count the markers at the stride of this suffix list. -/
def count : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, w => (if w.testBit 62 then 1 else 0) + count n (w >>> 64)

/-- A pointwise bit certificate on a list justifies its entire aggregate count. -/
theorem count_eq {α : Type*} (xs : List α) (w : ℕ) (accept : α → Bool)
    (h : ∀ j : Fin xs.length, w.testBit (64*j.val+62) = accept (xs.get j)) :
    count xs.length w = xs.countP accept := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih =>
    have head := h ⟨0,by simp⟩
    change w.testBit 62 = accept x at head
    have rest := ih (w >>> 64) (fun j => by
      rw [Nat.testBit_shiftRight]
      have hj := h j.succ
      change w.testBit (64*(j.val+1)+62) = accept (xs.get j) at hj
      convert hj using 2
      omega)
    cases hbit : accept x <;> simp [count,head,hbit,rest,Nat.add_comm]

end QatlibOpenQuestions.MUB6.StageCPackedColumns
