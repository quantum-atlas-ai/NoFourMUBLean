import KernelAtlas.Joint2K
import KernelAtlas.SC175Replay.EdgeTables
import KernelAtlas.X.SC175.RowValues

/-! Bounded integer checks for rows of the published SC175 graph. -/

set_option autoImplicit false
set_option warningAsError true

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges

open NoFourMUBs.KernelAtlas

/-- Both original checker disjunctions at a fixed pair of released labels. -/
noncomputable def checkPair (i : Nat) (o u : Nat → Nat) (j : Nat) : Bool :=
  let a := labs2.getD i labD
  let b := labs2.getD j labD
  ((oR2 i).testBit j || edgeOB tab pq a b || jointOB tab cfg pq t2cfg tq2 a b (o j)) &&
  ((uR2 i).testBit j || edgeUB tab pq a b || jointUB tab cfg pq t2cfg tq2 a b (u j))

/-- The witnesses and kernel check for all neighbors of one released label. -/
structure Row (i : Nat) where
  orth : Nat → Nat
  unbiased : Nat → Nat
  valid : allNat 408 (checkPair i orth unbiased) = true

/-- Every released index in the half-open interval has its physical row proof. -/
def Rows (lo hi : Nat) : Prop := ∀ i, lo ≤ i → i < hi → Nonempty (Row i)

/-- Lift a single checked row to an interval. -/
theorem one {i : Nat} (row : Row i) : Rows i (i + 1) := by
  intro j hlo hhi
  have eq : j = i := by omega
  subst j
  exact ⟨row⟩

/-- Join consecutive verified row intervals without rerunning the integer tests. -/
theorem join {lo mid hi : Nat} (left : Rows lo mid) (right : Rows mid hi) : Rows lo hi := by
  intro i hlo hhi
  by_cases hm : i < mid
  · exact left i hlo hm
  · exact right i (by omega) hhi

/-- Checking a bounded predicate at every index suffices for the integer traversal. -/
private theorem allNat_intro {n : Nat} {f : Nat → Bool} (h : ∀ i < n, f i = true) :
    allNat n f = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (f n && allNat n f) = true
    exact Bool.and_eq_true_iff.mpr ⟨h n (by omega), ih (fun i hi => h i (by omega))⟩

/-- Combine bounded kernel decisions without importing the continuous edge soundness proofs. -/
theorem checked_ranges {n : Nat} {f : Nat → Bool} (ranges : List (Nat × Nat))
    (cover : allNat n (fun i => ranges.any fun p => decide (p.1 ≤ i ∧ i < p.1 + p.2)) = true)
    (parts : ∀ p ∈ ranges, allNat p.2 (fun i => f (p.1 + i)) = true) : allNat n f = true := by
  apply allNat_intro
  intro i hi
  obtain ⟨p, hp, contains⟩ := List.any_eq_true.mp (allNat_spec cover i hi)
  simp only [decide_eq_true_eq] at contains
  have valid := allNat_spec (parts p hp) (i - p.1) (by omega)
  rwa [show p.1 + (i - p.1) = i by omega] at valid

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
