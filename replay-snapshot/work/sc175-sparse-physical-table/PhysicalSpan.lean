import KernelAtlas.X.SC175.PairReplay.SparseRows
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.RowValues

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NoFourMUBs.KernelAtlas.X.SC175.PairReplay
open NoFourMUBs.KernelAtlas

/-- The actual two removed-edge checks specialized to one source label. -/
noncomputable def tests (i : Nat) (o u : Nat → Nat) (j : Nat) : Bool :=
  ((oR2 i).testBit j || edgeOB tab pq (labs2.getD i labD) (labs2.getD j labD) ||
    jointOB tab cfg pq t2cfg tq2 (labs2.getD i labD) (labs2.getD j labD) (o j)) &&
  ((uR2 i).testBit j || edgeUB tab pq (labs2.getD i labD) (labs2.getD j labD) ||
    jointUB tab cfg pq t2cfg tq2 (labs2.getD i labD) (labs2.getD j labD) (u j))

/-- The two physical multipliers for every neighbor of the actual labeled row. -/
structure PhysicalRow (i : Nat) where
  o : Nat → Nat
  u : Nat → Nat
  valid : allNat 408 (tests i o u) = true

abbrev Span (lo hi : Nat) : Prop := ∀ i, lo ≤ i → i < hi → Nonempty (PhysicalRow i)

theorem singleton {i : Nat} (r : PhysicalRow i) : Span i (i+1) := by
  intro j lo hi
  have eq : j = i := by omega
  subst j
  exact ⟨r⟩

theorem union {lo mid hi : Nat} (x : Span lo mid) (y : Span mid hi) : Span lo hi := by
  intro i lb ub
  by_cases before : i < mid
  · exact x i lb before
  · exact y i (by omega) ub

end NoFourMUBs.KernelAtlas.X.SC175.PairReplay
