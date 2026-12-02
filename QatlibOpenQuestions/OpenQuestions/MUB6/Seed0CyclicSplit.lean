module

public import QatlibOpenQuestions.OpenQuestions.MUB6.StageCCyclicColumn
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstRoundedCenter
import Mathlib.Tactic.FinCases

/-! Split the first-seed coarse column sums into reusable three- and two-digit tables.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace QatlibOpenQuestions.MUB6.Seed0CyclicSplit
open StageCCyclicColumn

/-- All 36 quantized phase entries in source row-major order. -/
def ticks : Matrix (Fin 6) (Fin 6) ℤ :=
  !![-2, 19, 8, 45, -33, -36;
    -66, -88, -250, 70, 164, 170;
    7, -171, 184, 252, -41, -231;
    15, 197, -185, -146, -50, 168;
    16, 216, 222, -19, -301, -135;
    30, -174, 21, -201, 261, 63]

/-- Kernel binding of the discrete column offsets to the binary64 Stage C center. -/
theorem ticks_binding : ∀ i j, ticks i j = snap (SeedAtlas.FirstRoundedCenter.stored i j) := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- Midpoint in units of one 576th of a turn. -/
def midTick (d : Fin 12) : ℤ := 24*(2*(d:ℤ)+1)

/-- Fixed row and the first three free phases. -/
def leftPart (a b c : Fin 12) (i : Fin 6) : ℤ × ℤ :=
  entry (-ticks 0 i) + entry (midTick a - ticks 1 i) +
    entry (midTick b - ticks 2 i) + entry (midTick c - ticks 3 i)

/-- Remaining two free phases. -/
def rightPart (d e : Fin 12) (i : Fin 6) : ℤ × ℤ :=
  entry (midTick d - ticks 4 i) + entry (midTick e - ticks 5 i)

/-- Splitting the sum preserves its exact real and imaginary integer coordinates. -/
theorem split_code (b : Fin 5 → Fin 12) (i : Fin 6) :
    leftPart (b 0) (b 1) (b 2) i + rightPart (b 3) (b 4) i =
      code (fun j => coarseTicks b j - snap (SeedAtlas.FirstRoundedCenter.stored j i)) := by
  simp_rw [←ticks_binding]
  apply Prod.ext <;> simp [leftPart, rightPart, code, midTick, coarseTicks, Fin.sum_univ_succ] <;> ring

/-- One exact partial sum for each column. -/
structure Six where
  c0 : ℤ × ℤ
  c1 : ℤ × ℤ
  c2 : ℤ × ℤ
  c3 : ℤ × ℤ
  c4 : ℤ × ℤ
  c5 : ℤ × ℤ

/-- Memoize the six columns before taking all pairs of partial sums. -/
def six (f : Fin 6 → ℤ × ℤ) : Six := ⟨f 0, f 1, f 2, f 3, f 4, f 5⟩

/-- Short-circuit when any physical column rules out the bin. -/
def flag (p q : Six) : Bool :=
  seed0Coarse.miss (p.c0+q.c0) || seed0Coarse.miss (p.c1+q.c1) ||
  seed0Coarse.miss (p.c2+q.c2) || seed0Coarse.miss (p.c3+q.c3) ||
  seed0Coarse.miss (p.c4+q.c4) || seed0Coarse.miss (p.c5+q.c5)

/-- The decision for one physical five-dimensional coarse bin. -/
def reject (b : Fin 5 → Fin 12) : Bool :=
  flag (six (leftPart (b 0) (b 1) (b 2))) (six (rightPart (b 3) (b 4)))

/-- Every positive decision has a column witness on the original center. -/
theorem witness (b : Fin 5 → Fin 12) (h : reject b = true) :
    ∃ i, seed0Coarse.miss (code (fun j => coarseTicks b j -
      snap (SeedAtlas.FirstRoundedCenter.stored j i))) = true := by
  simp only [reject, flag, six, Bool.or_eq_true] at h
  rcases h with (((((h|h)|h)|h)|h)|h)
  · exact ⟨0, split_code b 0 ▸ h⟩
  · exact ⟨1, split_code b 1 ▸ h⟩
  · exact ⟨2, split_code b 2 ▸ h⟩
  · exact ⟨3, split_code b 3 ▸ h⟩
  · exact ⟨4, split_code b 4 ▸ h⟩
  · exact ⟨5, split_code b 5 ▸ h⟩

/-- Enumerate the two-digit suffixes once for all coarse cells. -/
def suffixes : List Six := (List.finRange 12).flatMap fun d =>
  (List.finRange 12).map fun e => six (rightPart d e)

/-- Count rejected coarse boxes in one disjoint two-digit slice. -/
def rejectedRow (a b : Fin 12) : ℕ := (List.finRange 12).foldl
  (fun n c => n + suffixes.countP (flag (six (leftPart a b c)))) 0

/-- Count rejected coarse boxes with their first free digit fixed. -/
def rejectedAt (a : Fin 12) : ℕ := ((List.finRange 12).map (rejectedRow a)).sum

end QatlibOpenQuestions.MUB6.Seed0CyclicSplit
