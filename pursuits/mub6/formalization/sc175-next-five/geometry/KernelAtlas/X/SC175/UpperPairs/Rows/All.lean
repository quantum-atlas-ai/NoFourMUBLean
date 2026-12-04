import KernelAtlas.X.SC175.UpperPairs.Rows.Block000
import KernelAtlas.X.SC175.UpperPairs.Rows.Block024
import KernelAtlas.X.SC175.UpperPairs.Rows.Block048
import KernelAtlas.X.SC175.UpperPairs.Rows.Block072
import KernelAtlas.X.SC175.UpperPairs.Rows.Block096
import KernelAtlas.X.SC175.UpperPairs.Rows.Block120
import KernelAtlas.X.SC175.UpperPairs.Rows.Block144
import KernelAtlas.X.SC175.UpperPairs.Rows.Block168
import KernelAtlas.X.SC175.UpperPairs.Rows.Block192
import KernelAtlas.X.SC175.UpperPairs.Rows.Block216
import KernelAtlas.X.SC175.UpperPairs.Rows.Block240
import KernelAtlas.X.SC175.UpperPairs.Rows.Block264
import KernelAtlas.X.SC175.UpperPairs.Rows.Block288
import KernelAtlas.X.SC175.UpperPairs.Rows.Block312
import KernelAtlas.X.SC175.UpperPairs.Rows.Block336
import KernelAtlas.X.SC175.UpperPairs.Rows.Block360
import KernelAtlas.X.SC175.UpperPairs.Rows.Block384
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

/-- Physical witnesses for all 83436 ascending pairs of released labels. -/
theorem edges_checked (b d : Fin labs2.length) (order : b ≤ d) :
    ∃ o u : Nat, decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 b d o u = true :=
  ordered_of_rows (join (join (join (join Block000.checked Block024.checked) (join Block048.checked Block072.checked)) (join (join Block096.checked Block120.checked) (join Block144.checked Block168.checked))) (join (join (join Block192.checked Block216.checked) (join Block240.checked Block264.checked)) (join (join Block288.checked Block312.checked) (join Block336.checked (join Block360.checked Block384.checked))))) b d order

#print axioms edges_checked
run_cmd do
  for ax in ← Lean.collectAxioms ``edges_checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
