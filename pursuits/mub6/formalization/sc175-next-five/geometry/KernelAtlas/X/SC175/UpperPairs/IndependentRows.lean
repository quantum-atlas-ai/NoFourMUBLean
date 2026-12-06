import KernelAtlas.X.SC175.UpperPairs.Decision
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent
open NoFourMUBs.KernelAtlas
open NoFourMUBs.KernelAtlas.X.SC175.UpperPairs (decision)

noncomputable def rowDecision (tb : Tab) (c : Cfg) (pq : ParQ) (t : T2Cfg) (tq : TParQ)
    (labs : List Lab) (keepO keepU i j o u : Nat) : Bool :=
  let a := labs.getD i labD
  let b := labs.getD j labD
  ((keepO.testBit j || edgeOB tb pq a b || jointOB tb c pq t tq a b o) &&
   (keepU.testBit j || edgeUB tb pq a b || jointUB tb c pq t tq a b u))

/-- An independent pair witness is valid in any graph with the same two
retained bits in both directions. -/
theorem decision_of_rowDecision {tb : Tab} {c : Cfg} {pq : ParQ} {t : T2Cfg} {tq : TParQ}
    {labs : List Lab} {oR uR : Nat → Nat} {keepO keepU i j o u : Nat}
    (ho : (oR i).testBit j = keepO.testBit j)
    (hor : (oR j).testBit i = keepO.testBit j)
    (hu : (uR i).testBit j = keepU.testBit j)
    (hur : (uR j).testBit i = keepU.testBit j)
    (h : rowDecision tb c pq t tq labs keepO keepU i j o u = true) :
    decision tb c pq t tq labs oR uR i j o u = true := by
  simpa only [decision, rowDecision, ho, hor, hu, hur, Bool.and_self] using h

/-- A row's expensive physical tests depend only on the source input and its
own retained upper-triangular bits, not on the assembled adjacency graph. -/
structure RowCert (tb : Tab) (c : Cfg) (pq : ParQ) (t : T2Cfg) (tq : TParQ)
    (labs : List Lab) (n i : Nat) where
  keepO : Nat
  keepU : Nat
  orth : Nat → Nat
  unbiased : Nat → Nat
  checked : allNat (n-i) (fun k =>
    rowDecision tb c pq t tq labs keepO keepU i (i+k) (orth (i+k)) (unbiased (i+k))) = true

/-- Cheap graph-only check, independent of the rational edge inequalities. -/
def agrees (oR uR : Nat → Nat) (keepO keepU i j : Nat) : Bool :=
  (((oR i).testBit j == keepO.testBit j) && ((oR j).testBit i == keepO.testBit j)) &&
  (((uR i).testBit j == keepU.testBit j) && ((uR j).testBit i == keepU.testBit j))

theorem pair_of_row {tb : Tab} {c : Cfg} {pq : ParQ} {t : T2Cfg} {tq : TParQ}
    {labs : List Lab} {n i j : Nat} {oR uR : Nat → Nat}
    (row : RowCert tb c pq t tq labs n i)
    (graph : allNat (n-i) (fun k => agrees oR uR row.keepO row.keepU i (i+k)) = true)
    (hij : i ≤ j) (hj : j < n) :
    ∃ o u, decision tb c pq t tq labs oR uR i j o u = true := by
  have within : j-i < n-i := by omega
  have physical := allNat_spec row.checked (j-i) within
  have bits := allNat_spec graph (j-i) within
  rw [show i+(j-i)=j by omega] at physical bits
  simp only [agrees, Bool.and_eq_true, beq_iff_eq] at bits
  exact ⟨row.orth j, row.unbiased j,
    decision_of_rowDecision bits.1.1 bits.1.2 bits.2.1 bits.2.2 physical⟩

/-- Assemble arbitrary independently checked rows after binding their retained
bits to the actual final graph. -/
theorem ordered_of_rows {tb : Tab} {c : Cfg} {pq : ParQ} {t : T2Cfg} {tq : TParQ}
    {labs : List Lab} {n : Nat} {oR uR : Nat → Nat}
    (len : labs.length = n)
    (rows : ∀ i < n, ∃ row : RowCert tb c pq t tq labs n i,
      allNat (n-i) (fun k => agrees oR uR row.keepO row.keepU i (i+k)) = true)
    (b d : Fin labs.length) (order : b ≤ d) :
    ∃ o u, decision tb c pq t tq labs oR uR b d o u = true := by
  have bi : b.val < n := by simpa only [len] using b.isLt
  have di : d.val < n := by simpa only [len] using d.isLt
  obtain ⟨row, hgraph⟩ := rows b.val bi
  exact pair_of_row row hgraph order di

#print axioms ordered_of_rows
run_cmd do
  for decl in [``decision_of_rowDecision, ``pair_of_row, ``ordered_of_rows] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent
