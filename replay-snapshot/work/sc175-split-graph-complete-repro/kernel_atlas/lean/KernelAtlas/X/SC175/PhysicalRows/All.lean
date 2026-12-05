import KernelAtlas.X.SC175.PhysicalRows.Block000
import KernelAtlas.X.SC175.PhysicalRows.Block024
import KernelAtlas.X.SC175.PhysicalRows.Block048
import KernelAtlas.X.SC175.PhysicalRows.Block072
import KernelAtlas.X.SC175.PhysicalRows.Block096
import KernelAtlas.X.SC175.PhysicalRows.Block120
import KernelAtlas.X.SC175.PhysicalRows.Block144
import KernelAtlas.X.SC175.PhysicalRows.Block168
import KernelAtlas.X.SC175.PhysicalRows.Block192
import KernelAtlas.X.SC175.PhysicalRows.Block216
import KernelAtlas.X.SC175.PhysicalRows.Block240
import KernelAtlas.X.SC175.PhysicalRows.Block264
import KernelAtlas.X.SC175.PhysicalRows.Block288
import KernelAtlas.X.SC175.PhysicalRows.Block312
import KernelAtlas.X.SC175.PhysicalRows.Block336
import KernelAtlas.X.SC175.PhysicalRows.Block360
import KernelAtlas.X.SC175.PhysicalRows.Block384
import KernelAtlas.X.SC175.SparseEdges
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

/-- The complete original SC175 adjacency graph has valid physical edge witnesses. -/
theorem edges_checked : ∃ HO HU, edgesOK2 tab cfg pq t2cfg tq2 labs2 oR2 uR2 HO HU = true :=
  checked_tables (join (join (join (join Block000.checked Block024.checked) (join Block048.checked Block072.checked)) (join (join Block096.checked Block120.checked) (join Block144.checked Block168.checked))) (join (join (join Block192.checked Block216.checked) (join Block240.checked Block264.checked)) (join (join Block288.checked Block312.checked) (join Block336.checked (join Block360.checked Block384.checked)))))

#print axioms edges_checked
run_cmd do
  for ax in ← Lean.collectAxioms ``edges_checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
