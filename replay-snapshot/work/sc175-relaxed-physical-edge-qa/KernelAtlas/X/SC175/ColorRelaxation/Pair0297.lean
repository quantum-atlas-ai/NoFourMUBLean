import KernelAtlas.X.SC175.ColorRelaxation.Data
import KernelAtlas.X.SC175.UpperPairs.Decision
import KernelAtlas.X.SC175.PhysicalRows.Pair0297
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

/-- On the same published pair, the relaxed graph retains U and reuses the checked original O witness. -/
theorem pair0297 :
    UpperPairs.decision tab cfg pq t2cfg tq2 labs2 orth cross 0 297 0x883ff4af743d9575a7ab44fad5c10b4d391 0 = true := by
  have physical := SparseEdges.Row000.pair_uses_joint.2.2.1
  change jointOB tab cfg pq t2cfg tq2 (labs2.getD 0 labD)
    (labs2.getD 297 labD) 0x883ff4af743d9575a7ab44fad5c10b4d391 = true at physical
  have retained : ((cross 0).testBit 297 && (cross 297).testBit 0) = true := by
    decide +kernel
  simp only [UpperPairs.decision, physical, retained, Bool.or_true, Bool.true_or, Bool.and_self]

#print axioms pair0297
run_cmd do
  for ax in ← Lean.collectAxioms ``pair0297 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
