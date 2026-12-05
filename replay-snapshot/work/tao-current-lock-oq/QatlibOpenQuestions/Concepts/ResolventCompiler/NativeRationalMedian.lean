module

public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.HeterogeneousBlockMedian
public import Mathlib.Data.List.GetD

@[expose] public section

open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-! OQ local candidate. A computable rational comparison sort returns
the actual median and its comparison count. Real sorting is used only
as a proof reference through an exact value/counter cast identity. -/
set_option autoImplicit false
namespace Qatlib.NativeRationalMedianCandidate

def insertCounted (x : ℚ) : List ℚ → List ℚ × ℕ
  | [] => ([x],0)
  | y :: ys => if x ≤ y then (x :: y :: ys,1)
    else let p := insertCounted x ys; (y :: p.1,p.2+1)

def sortCounted : List ℚ → List ℚ × ℕ
  | [] => ([],0)
  | x :: xs => let p := sortCounted xs; let q := insertCounted x p.1; (q.1,p.2+q.2)

theorem insert_cast (x : ℚ) (l : List ℚ) :
    ((insertCounted x l).1.map (fun q : ℚ => (q : ℝ)),(insertCounted x l).2)=
      insertSortedCounted (x : ℝ) (l.map (fun q : ℚ => (q : ℝ))) := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : x ≤ y
    · have hr : (x : ℝ) ≤ y := by exact_mod_cast h
      simp [insertCounted,insertSortedCounted,h,hr]
    · have hr : ¬ (x : ℝ) ≤ y := by exact_mod_cast h
      simp [insertCounted,insertSortedCounted,h,hr,← ih]

theorem sort_cast (l : List ℚ) :
    ((sortCounted l).1.map (fun q : ℚ => (q : ℝ)),(sortCounted l).2)=
      insertionSortCounted (l.map (fun q : ℚ => (q : ℝ))) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sortCounted,List.map_cons,insertionSortCounted,← ih]
    have h := insert_cast x (sortCounted xs).1
    rw [← h]

def median (r : ℕ) (v : Fin (2*r+1) → ℚ) : ℚ := (sortCounted (List.ofFn v)).1.getD r 0
def comparisons (r : ℕ) (v : Fin (2*r+1) → ℚ) : ℕ := (sortCounted (List.ofFn v)).2

theorem median_cast (r : ℕ) (v : Fin (2*r+1) → ℚ) :
    (median r v : ℝ)=sortedBlockMedian r (fun i => (v i : ℝ)) := by
  have h := congrArg (fun p : List ℝ × ℕ => p.1.getD r 0) (sort_cast (List.ofFn v))
  dsimp only at h
  have hg := List.getD_map (l := (sortCounted (List.ofFn v)).1) (d := (0 : ℚ)) (n := r) (fun q : ℚ => (q : ℝ))
  simp only [Rat.cast_zero] at hg
  rw [hg,List.map_ofFn] at h
  exact h

theorem comparison_bound (r : ℕ) (v : Fin (2*r+1) → ℚ) : comparisons r v ≤ (2*r+1)^2 := by
  have h := congrArg Prod.snd (sort_cast (List.ofFn v))
  have hb := insertionSortCounted_cost_le ((List.ofFn v).map (fun q : ℚ => (q : ℝ)))
  rw [← h] at hb
  simpa only [comparisons,List.length_map,List.length_ofFn,pow_two] using hb

theorem majority (r : ℕ) (v : Fin (2*r+1) → ℚ) (θ ε : ℝ) (hε : 0 ≤ ε)
    (hmed : ε < |(median r v : ℝ)-θ|) :
    r+1 ≤ (Finset.univ.filter (fun i => ε < |(v i : ℝ)-θ|)).card := by
  rw [median_cast] at hmed
  exact heterogeneous_sorted_median_majority_witness r (fun i => (v i : ℝ)) θ ε hε hmed

#print axioms insert_cast
#print axioms sort_cast
#print axioms median_cast
#print axioms comparison_bound
#print axioms majority
end Qatlib.NativeRationalMedianCandidate
