import KernelAtlas.X.SC175.RowValues
import KernelAtlas.X.SC175.ColorCertificate.Checks
import Lean.Elab.Command
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.ColorCertificate

private noncomputable def sameRow (v : Nat) : Bool := (oR2 v == orth v) && (uR2 v == cross v)

private theorem checked : rowsPass sameRow 0 408 = true := by decide +kernel

/-- All original row-tree lookups agree with the two bit masks used by the SC175 coloring. -/
theorem source_rows (v : Nat) (hv : v < 408) : oR2 v = orth v ∧ uR2 v = cross v := by
  have cell := (List.all_eq_true.mp checked) v (List.mem_range.mpr hv)
  simpa [sameRow] using cell

#print axioms source_rows
run_cmd do
  for ax in ← Lean.collectAxioms ``source_rows do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175.ColorCertificate
