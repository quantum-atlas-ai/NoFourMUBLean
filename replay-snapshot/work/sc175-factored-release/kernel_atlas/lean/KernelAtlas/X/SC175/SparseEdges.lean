import KernelAtlas.Joint2S
import KernelAtlas.X.SC175.Rows2
import Init.Data.List.OfFn
import Lean.Util.CollectAxioms

/-! Physical edge replay using row-local witnesses for the published SC175 graph. -/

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

/-- Present a finite index-based witness as a table accepted by the original checker. -/
def hintTable (pick : Nat → Nat → Nat) : List (List Nat) :=
  List.ofFn fun i : Fin 408 => List.ofFn fun j : Fin 408 => pick i j

/-- In-range table lookups reproduce the multiplier at each ordered pair. -/
private theorem hint_at (pick : Nat → Nat → Nat) {i j : Nat} (hi : i < 408) (hj : j < 408) :
    hintAt (hintTable pick) i j = pick i j := by
  simp [hintAt, hintTable, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, hj]

/-- Assemble the original physical checker proposition on its original labels and adjacency bits. -/
theorem checked_tables (rows : Rows 0 408) :
    ∃ HO HU, edgesOK2 tab cfg pq t2cfg tq2 labs2 oR2 uR2 HO HU = true := by
  classical
  let row (i : Nat) (h : i < 408) := Classical.choice (rows i (Nat.zero_le _) h)
  let orth i := if h : i < 408 then (row i h).orth else fun _ => 0
  let unbiased i := if h : i < 408 then (row i h).unbiased else fun _ => 0
  refine ⟨hintTable orth, hintTable unbiased, ?_⟩
  have len : labs2.length = 408 := by decide +kernel
  unfold edgesOK2
  simp only [len, allNat_iff]
  intro i hi j hj
  rw [hint_at orth hi hj, hint_at unbiased hi hj]
  simpa only [orth, unbiased, dif_pos hi, checkPair] using (allNat_iff.mp (row i hi).valid) j hj

#print axioms checked_tables
run_cmd do
  for ax in ← Lean.collectAxioms ``checked_tables do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
