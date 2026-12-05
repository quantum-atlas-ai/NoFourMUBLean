import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.CapBoxRange

/-- Closed interval whose endpoints are integers in a shared scale. -/
structure Range where
  lo : ℤ
  hi : ℤ

/-- Membership before dividing out the shared scale. -/
def Range.Mem (a : Range) (x : ℝ) : Prop := (a.lo : ℝ) ≤ x ∧ x ≤ (a.hi : ℝ)

/-- Add interval endpoints. -/
def Range.add (a b : Range) : Range := ⟨a.lo + b.lo, a.hi + b.hi⟩

/-- Multiply two intervals at the product of their original scales. -/
def Range.mul (a b : Range) : Range :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩

/-- Square an interval while keeping the exact nonnegative lower endpoint. -/
def Range.square (a : Range) : Range :=
  ⟨if 0 ≤ a.lo then a.lo*a.lo else if a.hi ≤ 0 then a.hi*a.hi else 0,
   max (a.lo*a.lo) (a.hi*a.hi)⟩

/-- Embed an integer as a point interval. -/
def Range.point (n : ℤ) : Range := ⟨n, n⟩

/-- An integer point interval contains the same real point. -/
theorem point_mem (n : ℤ) : (Range.point n).Mem n := ⟨le_rfl, le_rfl⟩

/-- Addition preserves containment. -/
theorem add_mem {a b : Range} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (a.add b).Mem (x+y) := by
  unfold Range.Mem Range.add
  push_cast
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

private theorem scale_mem {l x u c : ℝ} (lo : l ≤ x) (hi : x ≤ u) :
    min (l*c) (u*c) ≤ x*c ∧ x*c ≤ max (l*c) (u*c) := by
  rcases le_total 0 c with c0 | c0
  · exact ⟨(min_le_left ..).trans (mul_le_mul_of_nonneg_right lo c0),
      (mul_le_mul_of_nonneg_right hi c0).trans (le_max_right ..)⟩
  · exact ⟨(min_le_right ..).trans (mul_le_mul_of_nonpos_right hi c0),
      (mul_le_mul_of_nonpos_right lo c0).trans (le_max_left ..)⟩

/-- The four products of endpoints enclose the product of any members. -/
theorem mul_mem {a b : Range} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (a.mul b).Mem (x*y) := by
  have al := scale_mem hy.1 hy.2 (c := (a.lo : ℝ))
  have au := scale_mem hy.1 hy.2 (c := (a.hi : ℝ))
  have ax := scale_mem hx.1 hx.2 (c := y)
  unfold Range.Mem Range.mul
  push_cast
  simp only [mul_comm _ (a.lo : ℝ), mul_comm _ (a.hi : ℝ)] at al au
  exact ⟨(min_le_min al.1 au.1).trans ax.1, ax.2.trans (max_le_max al.2 au.2)⟩

/-- Sharp squared endpoints enclose the square of any member. -/
theorem square_mem {a : Range} {x : ℝ} (hx : a.Mem x) :
    a.square.Mem (x*x) := by
  obtain ⟨lo, hi⟩ := hx
  unfold Range.Mem Range.square
  have upper : x*x ≤ max ((a.lo:ℝ)*(a.lo:ℝ)) ((a.hi:ℝ)*(a.hi:ℝ)) := by
    rcases le_total 0 x with hx | hx
    · exact (show x*x ≤ (a.hi:ℝ)*(a.hi:ℝ) by nlinarith [mul_nonneg (sub_nonneg.mpr hi) (add_nonneg hx (hx.trans hi))]).trans (le_max_right ..)
    · exact (show x*x ≤ (a.lo:ℝ)*(a.lo:ℝ) by nlinarith [mul_nonneg (sub_nonneg.mpr lo) (neg_nonneg.mpr (add_nonpos (lo.trans hx) hx))]).trans (le_max_left ..)
  refine ⟨?_, by push_cast; exact upper⟩
  split_ifs with h h'
  · push_cast
    have h0 : 0 ≤ (a.lo : ℝ) := by exact_mod_cast h
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) (add_nonneg h0 (h0.trans lo))]
  · push_cast
    have h0 : (a.hi : ℝ) ≤ 0 := by exact_mod_cast h'
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (neg_nonneg.mpr (add_nonpos (hi.trans h0) h0))]
  · simpa only [Int.cast_zero] using mul_self_nonneg x

#print axioms mul_mem
#print axioms square_mem
run_cmd do
  for decl in [``point_mem, ``add_mem, ``mul_mem, ``square_mem] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.CapBoxRange
