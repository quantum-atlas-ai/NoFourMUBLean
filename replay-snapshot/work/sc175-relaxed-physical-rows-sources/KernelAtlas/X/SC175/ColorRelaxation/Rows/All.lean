import KernelAtlas.X.SC175.ColorRelaxation.Rows.Block000
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Block024
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Block048
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Block072
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Block096
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Block120
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Block144
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Block168
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Block192
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Block216
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Block240
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Block264
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Block288
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Block312
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Block336
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Block360
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Block384
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

/-- Every ascending pair of the original 408 labels has the relaxed-graph physical witnesses. -/
theorem edges_checked (b d : Fin labs2.length) (order : b ≤ d) :
    ∃ o u : Nat, UpperPairs.decision tab cfg pq t2cfg tq2 labs2 orth cross b d o u = true :=
  ordered_of_rows (join (join (join (join Block000.checked Block024.checked) (join Block048.checked Block072.checked)) (join (join Block096.checked Block120.checked) (join Block144.checked Block168.checked))) (join (join (join Block192.checked Block216.checked) (join Block240.checked Block264.checked)) (join (join Block288.checked Block312.checked) (join Block336.checked (join Block360.checked Block384.checked))))) b d order

#print axioms edges_checked
run_cmd do
  for ax in ← Lean.collectAxioms ``edges_checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
