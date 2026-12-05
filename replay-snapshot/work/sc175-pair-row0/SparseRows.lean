import KernelAtlas.Joint2S
import Init.Data.List.OfFn
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace NoFourMUBs.KernelAtlas.X.SC175.PairReplay
open NoFourMUBs.KernelAtlas

/-- A multiplier chosen at each ordered pair of real labels becomes an ordinary Stage C hint table. -/
def hintTable (n : Nat) (pick : Nat → Nat → Nat) : List (List Nat) :=
  List.ofFn fun i : Fin n => List.ofFn fun j : Fin n => pick i j

/-- Every in-range lookup in the physical checker receives exactly its own chosen multiplier. -/
theorem at_pair (n : Nat) (pick : Nat → Nat → Nat) {i j : Nat} (hi : i < n) (hj : j < n) :
    hintAt (hintTable n pick) i j = pick i j := by
  simp [hintAt, hintTable, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, hj]

/-- Row proofs using the published physical tests instantiate the two actual tables of the joint checker. -/
theorem checked_edges {tb : Tab} {c : Cfg} {pq : ParQ} {t : T2Cfg} {tq : TParQ}
    {labs : List Lab} {oR uR : Nat → Nat} (o u : Nat → Nat → Nat)
    (rows : ∀ i < labs.length, allNat labs.length (fun j =>
      ((oR i).testBit j || edgeOB tb pq (labs.getD i labD) (labs.getD j labD) ||
        jointOB tb c pq t tq (labs.getD i labD) (labs.getD j labD) (o i j)) &&
      ((uR i).testBit j || edgeUB tb pq (labs.getD i labD) (labs.getD j labD) ||
        jointUB tb c pq t tq (labs.getD i labD) (labs.getD j labD) (u i j))) = true) :
    edgesOK2 tb c pq t tq labs oR uR (hintTable labs.length o) (hintTable labs.length u) = true := by
  apply allNat_iff.mpr
  intro i hi
  apply allNat_iff.mpr
  intro j hj
  rw [at_pair labs.length o hi hj, at_pair labs.length u hi hj]
  exact (allNat_iff.mp (rows i hi)) j hj

#print axioms checked_edges
run_cmd do
  for ax in ← Lean.collectAxioms ``checked_edges do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175.PairReplay
