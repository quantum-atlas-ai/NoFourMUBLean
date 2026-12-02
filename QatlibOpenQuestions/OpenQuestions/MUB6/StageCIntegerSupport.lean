module

public import QatlibOpenQuestions.OpenQuestions.MUB6.StageCDiscreteSupport
import Mathlib.Algebra.BigOperators.Ring.Finset
import Lean.Util.CollectAxioms

/-!
# Integral witnesses for the direct and quadratic Stage C edge tests
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.StageCSupport
open TaoPhaseGrid

/-- The source lookup approximates each component with denominator 100,000,000. -/
abbrev scale : ℤ := 100000000

def rowInt (k : Fin 6 → Fin 576) : ℤ × ℤ :=
  (∑ i, (integerTable (k i).val).1, ∑ i, (integerTable (k i).val).2)

def scoreInt (p : ℤ × ℤ) := p.1^2 + p.2^2

def gradInt (k : Fin 6 → Fin 576) (p : ℤ × ℤ) : ℤ :=
  ∑ i, let z := integerTable (k i).val
       (|p.1*z.2 - p.2*z.1| + 25*scale)^2

private theorem row_components (k : Fin 6 → Fin 576) :
    rowRe k = ((rowInt k).1:ℚ)/scale ∧ rowIm k = ((rowInt k).2:ℚ)/scale := by
  norm_num [rowRe, rowIm, rowInt, lo, unpack, div_eq_mul_inv, Finset.sum_mul, scale]

theorem roundedScore_integer (k : Fin 6 → Fin 576) :
    roundedScore k = (scoreInt (rowInt k) : ℚ)/(scale:ℚ)^2 := by
  rw [roundedScore, (row_components k).1, (row_components k).2]
  simp only [scoreInt, Int.cast_add, Int.cast_pow]
  ring

theorem gradUpperSq_integer (k : Fin 6 → Fin 576) :
    gradUpperSq k = (gradInt k (rowInt k) : ℚ)/(scale:ℚ)^4 := by
  rw [gradUpperSq, gradInt, Int.cast_sum]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  set p := rowInt k
  set z := integerTable (k i).val
  have projected : projectedEntry k i = ((p.1*z.2 - p.2*z.1 : ℤ) : ℚ)/(scale:ℚ)^2 := by
    rw [projectedEntry, (row_components k).1, (row_components k).2]
    change (p.1:ℚ)/scale*((z.2:ℚ)/(10^8)) - (p.2:ℚ)/scale*((z.1:ℚ)/(10^8)) = _
    push_cast
    norm_num [scale]
    ring
  rw [projected, abs_div]
  simp only [Int.cast_pow, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_abs]
  norm_num [scale]
  ring

structure IntegerEdgeBounds where
  lower : Nat
  upper : Nat
  gradient : Nat
  time : Nat

def IntegerEdgeBounds.witness (e : IntegerEdgeBounds) (k : Fin 6 → Fin 576) : EdgeWitness :=
  ⟨k, (e.lower:ℚ)/scale, (e.upper:ℚ)/scale, (e.gradient:ℚ)/scale, (e.time:ℚ)/scale⟩

def IntegerEdgeBounds.check (e : IntegerEdgeBounds) (k : Fin 6 → Fin 576) : Bool :=
  let p := rowInt k
  let s := scoreInt p
  decide ((e.lower = 0 ∨ ((e.lower:ℤ)+12)^2 ≤ s) ∧
    12 ≤ e.upper ∧ s ≤ ((e.upper:ℤ)-12)^2 ∧
    gradInt k p ≤ ((e.gradient:ℤ)*scale)^2)

theorem IntegerEdgeBounds.check_sound (e : IntegerEdgeBounds) (k : Fin 6 → Fin 576)
    (h : e.check k = true) : (e.witness k).check = true := by
  obtain ⟨lower, minUpper, upper, gradient⟩ := of_decide_eq_true h
  apply decide_eq_true
  change 0 ≤ (e.lower:ℚ)/scale ∧
    ((e.lower:ℚ)/scale = 0 ∨ ((e.lower:ℚ)/scale+12/10^8)^2 ≤ roundedScore k) ∧
    12/10^8 ≤ (e.upper:ℚ)/scale ∧ roundedScore k ≤ ((e.upper:ℚ)/scale-12/10^8)^2 ∧
    0 ≤ (e.gradient:ℚ)/scale ∧ gradUpperSq k ≤ ((e.gradient:ℚ)/scale)^2 ∧ 0 ≤ (e.time:ℚ)/scale
  rw [roundedScore_integer, gradUpperSq_integer]
  refine ⟨by positivity, ?_, ?_, ?_, by positivity, ?_, by positivity⟩
  · rcases lower with h | h
    · simp [h]
    · right
      have hq : ((e.lower:ℚ)+12)^2 ≤ (scoreInt (rowInt k) : ℚ) := by exact_mod_cast h
      convert (div_le_div_of_nonneg_right hq (sq_nonneg (scale:ℚ))) using 1
      norm_num [scale]
      ring
  · have hq : (12:ℚ) ≤ e.upper := by exact_mod_cast minUpper
    exact div_le_div_of_nonneg_right hq (by norm_num)
  · have hq : (scoreInt (rowInt k) : ℚ) ≤ ((e.upper:ℚ)-12)^2 := by exact_mod_cast upper
    convert (div_le_div_of_nonneg_right hq (sq_nonneg (scale:ℚ))) using 1
    norm_num [scale]
    ring
  · have hq : (gradInt k (rowInt k):ℚ) ≤ ((e.gradient:ℚ)*scale)^2 := by exact_mod_cast gradient
    convert (div_le_div_of_nonneg_right hq (show (0:ℚ) ≤ (scale:ℚ)^4 by positivity)) using 1
    norm_num [scale]
    ring

def IntegerEdgeBounds.rejectsO (e : IntegerEdgeBounds) : Bool :=
  let l : ℤ := e.lower
  let u : ℤ := e.upper
  let g : ℤ := e.gradient
  let t : ℤ := e.time
  decide (244948975*t < l*scale ∨ 2*g*t*scale + u*t^2 < 2*l^2*scale)

def IntegerEdgeBounds.rejectsU (e : IntegerEdgeBounds) : Bool :=
  let l : ℤ := e.lower
  let u : ℤ := e.upper
  let g : ℤ := e.gradient
  let t : ℤ := e.time
  let error := 2*g*t*scale + (6*scale+u)*t^2
  decide (244948975*(scale+t) < l*scale ∨ u*scale+244948975*t < 244948974*scale ∨
    error < (6*scale^2-u^2)*scale ∨ error < (l^2-6*scale^2)*scale)

private theorem cast_strict {a b : ℤ} (h : a < b) : (a:ℚ) < (b:ℚ) := by exact_mod_cast h

theorem IntegerEdgeBounds.rejectsO_sound (e : IntegerEdgeBounds) (k : Fin 6 → Fin 576)
    (h : e.rejectsO = true) : (e.witness k).rejectsO = true := by
  apply decide_eq_true
  change 244948975/10^8*((e.time:ℚ)/scale) < (e.lower:ℚ)/scale ∨
    ((e.gradient:ℚ)/scale)*((e.time:ℚ)/scale) + (e.upper:ℚ)/scale*(((e.time:ℚ)/scale)^2/2)
      < ((e.lower:ℚ)/scale)^2
  rcases of_decide_eq_true h with h | h
  · left
    have hh := cast_strict h
    push_cast [scale] at hh
    norm_num [scale]
    linarith only [hh]
  · right
    have hh := cast_strict h
    push_cast [scale] at hh
    norm_num [scale]
    linarith only [hh]

theorem IntegerEdgeBounds.rejectsU_sound (e : IntegerEdgeBounds) (k : Fin 6 → Fin 576)
    (h : e.rejectsU = true) : (e.witness k).rejectsU = true := by
  apply decide_eq_true
  dsimp only [IntegerEdgeBounds.witness]
  rcases of_decide_eq_true h with h | h | h | h
  · left
    have hh := cast_strict h
    push_cast [scale] at hh
    norm_num [scale]
    linarith only [hh]
  · right; left
    have hh := cast_strict h
    push_cast [scale] at hh
    norm_num [scale]
    linarith only [hh]
  · right; right; left
    have hh := cast_strict h
    push_cast [scale] at hh
    norm_num [scale]
    linarith only [hh]
  · right; right; right
    have hh := cast_strict h
    push_cast [scale] at hh
    norm_num [scale]
    linarith only [hh]

#print axioms IntegerEdgeBounds.check_sound
run_cmd do
  for n in [``IntegerEdgeBounds.check_sound, ``IntegerEdgeBounds.rejectsO_sound, ``IntegerEdgeBounds.rejectsU_sound] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end QatlibOpenQuestions.MUB6.StageCSupport
