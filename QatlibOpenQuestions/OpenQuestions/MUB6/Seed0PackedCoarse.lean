module

public import QatlibOpenQuestions.OpenQuestions.MUB6.StageCPackedCount
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0CyclicSplit
import Mathlib.Tactic.FinCases

/-! Word-parallel computation of the 144 suffix decisions for every first-seed coarse prefix.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0PackedCoarse
open StageCCyclicColumn StageCPackedColumns Seed0CyclicSplit

/-- Componentwise radius for an integer complex sum. -/
def small (z : Pair) (n : ℤ) : Prop := |z.1| ≤ n ∧ |z.2| ≤ n

private theorem small_add {z u : Pair} {n m : ℤ} (h : small z n) (k : small u m) :
    small (z+u) (n+m) :=
  ⟨(abs_add_le _ _).trans (add_le_add h.1 k.1), (abs_add_le _ _).trans (add_le_add h.2 k.2)⟩

private theorem entry_small (k : ℤ) : small (entry k) 100000000 := by
  have all : ∀ n : Fin 576, |(TaoPhaseGrid.integerTable n.val).1| ≤ 100000000 ∧
      |(TaoPhaseGrid.integerTable n.val).2| ≤ 100000000 := by decide +kernel
  exact all ⟨(k%576).toNat,by omega⟩

private theorem left_small (a b c : Fin 12) (i : Fin 6) : small (leftPart a b c i) 400000000 :=
  small_add (small_add (small_add (entry_small _) (entry_small _)) (entry_small _)) (entry_small _)

private theorem right_small (d e : Fin 12) (i : Fin 6) : small (rightPart d e i) 200000000 :=
  small_add (entry_small _) (entry_small _)

private theorem energy_bound (z : Pair) (h : small z 600000000) : energy z < mark := by
  obtain ⟨h1,h2⟩ := h
  have h1' := (sq_le_sq₀ (abs_nonneg _) (by decide : (0:ℤ) ≤ 600000000)).mpr h1
  have h2' := (sq_le_sq₀ (abs_nonneg _) (by decide : (0:ℤ) ≤ 600000000)).mpr h2
  rw [sq_abs] at h1' h2'
  unfold energy mark
  nlinarith only [h1',h2']

/-- Column projection of a cached six-tuple. -/
def getCol (q : Six) (i : Fin 6) : Pair := ![q.c0,q.c1,q.c2,q.c3,q.c4,q.c5] i

private theorem get_six (f : Fin 6 → Pair) (i : Fin 6) : getCol (six f) i = f i := by
  fin_cases i <;> rfl

private theorem suffix_small (s : Six) (h : s ∈ suffixes) (i : Fin 6) :
    small (getCol s i) 200000000 := by
  obtain ⟨d,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨e,_,eq⟩ := List.mem_map.mp h
  rw [←eq,get_six]
  exact right_small d e i

/-- The four prepacked suffix moments of a single column. -/
def sums (i : Fin 6) : Moments := moments (suffixes.map (fun s => getCol s i))

/-- A single word carrying all six tests, indexed by the suffix position. -/
def allBits (a b c : Fin 12) : ℕ :=
  let col := fun i => word seed0Coarse (leftPart a b c i) (sums i)
  col 0 ||| col 1 ||| col 2 ||| col 3 ||| col 4 ||| col 5

private theorem col_bit (a b c : Fin 12) (i : Fin 6) (j : Fin suffixes.length) :
    (word seed0Coarse (leftPart a b c i) (sums i)).testBit (64*j.val+62) =
      seed0Coarse.miss (leftPart a b c i + getCol (suffixes.get j) i) := by
  let cols := suffixes.map (fun s => getCol s i)
  let k : Fin cols.length := ⟨j.val,by simp [cols]⟩
  have bound (z : Pair) (hz : z ∈ cols) : energy (leftPart a b c i + z) < mark := by
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hz
    exact energy_bound _ (small_add (left_small a b c i) (suffix_small s hs i))
  have eq := word_bit seed0Coarse (leftPart a b c i) cols (by decide) (by decide) bound k
  simpa only [sums,cols,k,List.get_eq_getElem,List.getElem_map] using eq

/-- Each 62nd marker of a packed column word is the physical code's flag on that suffix. -/
theorem bits_spec (a b c : Fin 12) (j : Fin suffixes.length) :
    (allBits a b c).testBit (64*j.val+62) = flag (six (leftPart a b c)) (suffixes.get j) := by
  simp only [allBits, Nat.testBit_or, col_bit, flag, six]
  rfl

/-- Count every rejected suffix of one three-digit prefix. -/
def countPrefix (a b c : Fin 12) : ℕ := fastCount 144 (allBits a b c)

private theorem suffix_length : suffixes.length = 144 := by decide +kernel

theorem prefix_eq (a b c : Fin 12) : countPrefix a b c = suffixes.countP (flag (six (leftPart a b c))) := by
  unfold countPrefix
  rw [fast_eq 144 _ (by decide), ←suffix_length]
  exact count_eq suffixes _ _ (bits_spec a b c)

/-- Packed count of exactly the same disjoint coarse row as the unsplit kernel calculation. -/
def countRow (a b : Fin 12) : ℕ :=
  (List.finRange 12).foldl (fun n c => n + countPrefix a b c) 0

theorem row_eq (a b : Fin 12) : countRow a b = rejectedRow a b := by
  unfold countRow rejectedRow
  simp_rw [prefix_eq]

end QatlibOpenQuestions.MUB6.Seed0PackedCoarse
