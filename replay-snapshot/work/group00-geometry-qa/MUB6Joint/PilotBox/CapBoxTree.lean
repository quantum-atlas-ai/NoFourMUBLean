import MUB6Joint.PilotBox.CapBoxRange
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.CapBoxTree
open CapBoxRange
open scoped BigOperators

/-- A rational interval box in four normalized source coordinates. -/
abbrev Box := Fin 4 → Range

/-- Coordinatewise membership in the closed box. -/
def inside (b : Box) (x : Fin 4 → ℝ) : Prop := ∀ i, (b i).Mem (x i)

/-- Left child retaining the shared face at the cut. -/
def left (b : Box) (j : Fin 4) (cut : ℤ) : Box :=
  fun i => if i = j then ⟨(b i).lo, cut⟩ else b i

/-- Right child retaining the shared face at the cut. -/
def right (b : Box) (j : Fin 4) (cut : ℤ) : Box :=
  fun i => if i = j then ⟨cut, (b i).hi⟩ else b i

/-- Every point in the parent lies in one of the two closed children. -/
theorem split_mem {b : Box} {x : Fin 4 → ℝ} (hx : inside b x) (j : Fin 4) (cut : ℤ) :
    inside (left b j cut) x ∨ inside (right b j cut) x := by
  rcases le_total (x j) (cut : ℝ) with le | ge
  · left
    intro i
    by_cases eq : i = j
    · subst i
      simpa [left, Range.Mem] using And.intro (hx j).1 le
    · simpa [left, eq] using hx i
  · right
    intro i
    by_cases eq : i = j
    · subst i
      simpa [right, Range.Mem] using And.intro ge (hx j).2
    · simpa [right, eq] using hx i

/-- An interval containing the squared Euclidean length. -/
def sphere (b : Box) : Range :=
  ⟨∑ i, (b i).square.lo, ∑ i, (b i).square.hi⟩

/-- Sum the individual square enclosures over the original four coordinates. -/
theorem sphere_mem {b : Box} {x : Fin 4 → ℝ} (hx : inside b x) :
    (sphere b).Mem (∑ i, x i * x i) := by
  unfold sphere Range.Mem
  simp only [Int.cast_sum]
  exact ⟨Finset.sum_le_sum fun i _ => (square_mem (hx i)).1,
    Finset.sum_le_sum fun i _ => (square_mem (hx i)).2⟩

/-- An interval for the original integer cap normal against the normalized coordinates. -/
def capRange (v : Fin 4 → ℤ) (b : Box) : Range :=
  ⟨∑ i, ((Range.point (v i)).mul (b i)).lo, ∑ i, ((Range.point (v i)).mul (b i)).hi⟩

/-- The original linear cap readout is enclosed on every closed face. -/
theorem cap_mem {b : Box} {x : Fin 4 → ℝ} (hx : inside b x) (v : Fin 4 → ℤ) :
    (capRange v b).Mem (∑ i, (v i : ℝ) * x i) := by
  unfold capRange Range.Mem
  simp only [Int.cast_sum]
  exact ⟨Finset.sum_le_sum fun i _ => (mul_mem (point_mem (v i)) (hx i)).1,
    Finset.sum_le_sum fun i _ => (mul_mem (point_mem (v i)) (hx i)).2⟩

/-- A finite closed-box subdivision. Leaf labels index audited upper-bound tests. -/
inductive Tree where
  | leaf : Fin 3 → Tree
  | branch : Fin 4 → Tree → Tree → Tree

/-- Midpoint in integer ticks. The two children cover even when the midpoint is rounded. -/
def midpoint (b : Box) (i : Fin 4) : ℤ := ((b i).lo + (b i).hi) / 2

/-- Check every leaf of the computed subdivision. -/
def check (test : Fin 3 → Box → Bool) (b : Box) (tree : Tree) : Bool :=
  match tree with
  | .leaf label => test label b
  | .branch i l r =>
      let cut := midpoint b i
      check test (left b i cut) l && check test (right b i cut) r

/-- A verified subdivision proves the claim on the whole parent if the verified
leaf tests imply it throughout their closed boxes. -/
theorem sound (test : Fin 3 → Box → Bool) (P : (Fin 4 → ℝ) → Prop)
    (leaf_sound : ∀ label b x, test label b = true → inside b x → P x)
    (t : Tree) (b : Box) (checked : check test b t = true) (x : Fin 4 → ℝ)
    (mem : inside b x) : P x := by
  induction t generalizing b with
  | leaf label => exact leaf_sound label b x checked mem
  | branch i l r ihL ihR =>
      have both := Bool.and_eq_true_iff.mp checked
      rcases split_mem mem i (midpoint b i) with inL | inR
      · exact ihL _ both.1 inL
      · exact ihR _ both.2 inR

#print axioms sound
run_cmd do
  for decl in [``split_mem, ``sphere_mem, ``cap_mem, ``sound] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.CapBoxTree
