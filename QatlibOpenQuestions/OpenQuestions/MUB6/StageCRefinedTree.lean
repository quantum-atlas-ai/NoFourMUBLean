module

public import QatlibOpenQuestions.OpenQuestions.MUB6.StageCRefinedLabels
import Mathlib.Tactic.FinCases

/-! A closed terminal bin may be subdivided before choosing its physical label.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.StageCRefinedTree

/-- The five free coordinates are stored as integer midpoint numerators. -/
abbrev Ticks := Fin 5 → ℤ

/-- Scaled closed-box membership, before removal of the common physical phase. -/
def Inside (s : ℕ) (k : Ticks) (v : Fin 5 → ℝ) : Prop :=
  ∀ i, |192*(s:ℝ)*v i-(k i:ℝ)| ≤ 1

/-- Child midpoint on the grid with twice the denominator. -/
def child (k : Ticks) (b : Fin 5 → Bool) : Ticks :=
  fun i => 2*k i + if b i then 1 else -1

/-- The 32 closed children cover every boundary point of a parent box. -/
theorem child_cover {s : ℕ} {k : Ticks} {v : Fin 5 → ℝ} (h : Inside s k v) :
    ∃ b : Fin 5 → Bool, Inside (2*s) (child k b) v := by
  classical
  refine ⟨fun i => decide ((k i:ℝ) ≤ 192*(s:ℝ)*v i), fun i => ?_⟩
  obtain ⟨lo,hi⟩ := abs_le.mp (h i)
  by_cases b : (k i:ℝ) ≤ 192*(s:ℝ)*v i
  · simp only [child,decide_eq_true b,ite_true,Int.cast_add,Int.cast_mul,Int.cast_ofNat,
      Int.cast_one,Nat.cast_mul,Nat.cast_ofNat]
    apply abs_le.mpr
    constructor <;> linarith
  · simp only [child,decide_eq_false b,Bool.false_eq_true,ite_false,Int.cast_add,Int.cast_mul,
      Int.cast_ofNat,Int.cast_neg,Int.cast_one,Nat.cast_mul,Nat.cast_ofNat]
    apply abs_le.mpr
    constructor <;> linarith

/-- Continuous unscaled coordinates at any positive refinement scale. -/
theorem inside_iff {s : ℕ} (hs : 0 < s) (k : Ticks) (v : Fin 5 → ℝ) :
    Inside s k v ↔ ∀ i, |v i-(k i:ℝ)/(192*s)| ≤ 1/(192*s) := by
  have pos : 0 < (192:ℝ)*s := by positivity
  have eq (i : Fin 5) : v i-(k i:ℝ)/(192*s) = (192*s*v i-(k i:ℝ))/(192*s) := by
    field_simp [pos.ne']
  simp only [Inside,eq,abs_div,abs_of_pos pos,div_le_div_iff_of_pos_right pos]

/-- A finite refinement can assign a different label to each of its children. -/
inductive Tree where
  | leaf (label : Fin 741)
  | node (children : (Fin 5 → Bool) → Tree)

/-- Exact acceptance for every leaf of a finite 32-way tree. -/
def Valid (test : ℕ → Ticks → Fin 741 → Prop) : Tree → ℕ → Ticks → Prop
  | .leaf i, s, k => test s k i
  | .node ts, s, k => ∀ b, Valid test (ts b) (2*s) (child k b)

/-- Checked terminal leaves with possibly different owners supply a continuous cover. -/
theorem covers (t : Tree) (test : ℕ → Ticks → Fin 741 → Prop)
    (s : ℕ) (k : Ticks) (v : Fin 5 → ℝ) (atRoot : Inside s k v) (ok : Valid test t s k) :
    ∃ s' k' i, Inside s' k' v ∧ test s' k' i := by
  induction t generalizing s k with
  | leaf i => exact ⟨s,k,i,atRoot,ok⟩
  | node ts ih =>
    obtain ⟨b,inside⟩ := child_cover atRoot
    exact ih b _ _ inside (ok b)

/-- The child number is read from the five sign choices, most significant coordinate first. -/
def slot (b : Fin 5 → Bool) : ℕ :=
  16*(b 0).toNat + 8*(b 1).toNat + 4*(b 2).toNat + 2*(b 3).toNat + (b 4).toNat

/-- Lexicographic decoding of the 32 children of one box. -/
def bits (n : Fin 32) (i : Fin 5) : Bool := n.val.testBit (4-i.val)

private theorem complete_bits : ∀ b : Fin 5 → Bool, ∃ n : Fin 32, bits n = b := by decide +kernel

/-- A finite integer test consumes every child of each recorded internal node. -/
def check (test : ℕ → Ticks → Fin 741 → Bool) : Tree → ℕ → Ticks → Bool
  | .leaf i, s, k => test s k i
  | .node ts, s, k => (List.finRange 32).all fun n => check test (ts (bits n)) (2*s) (child k (bits n))

theorem check_sound (t : Tree) (test : ℕ → Ticks → Fin 741 → Bool)
    (s : ℕ) (k : Ticks) (ok : check test t s k = true) :
    Valid (fun a p i => test a p i = true) t s k := by
  induction t generalizing s k with
  | leaf i => exact ok
  | node ts ih =>
    intro b
    obtain ⟨n,rfl⟩ := complete_bits b
    exact ih (bits n) _ _ (List.all_eq_true.mp ok n (by simp))

end QatlibOpenQuestions.MUB6.StageCRefinedTree
