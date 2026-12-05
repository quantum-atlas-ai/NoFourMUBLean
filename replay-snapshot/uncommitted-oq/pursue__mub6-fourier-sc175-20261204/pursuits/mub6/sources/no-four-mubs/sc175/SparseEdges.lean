import KernelAtlas.Joint2S
import KernelAtlas.X.SC175.SparseEdgeChecks
import Init.Data.List.OfFn
import Lean.Util.CollectAxioms

/-! Physical edge replay using row-local witnesses for the published SC175 graph. -/

set_option autoImplicit false
set_option warningAsError true

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges

open NoFourMUBs.KernelAtlas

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
