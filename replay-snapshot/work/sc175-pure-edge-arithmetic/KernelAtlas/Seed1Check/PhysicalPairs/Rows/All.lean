import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block000
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block024
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block048
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block072
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block096
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block120
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block144
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block168
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block192
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block216
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block240
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block264
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block288
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block312
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block336
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block360
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block384
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block408
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block432
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block456
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block480
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block504
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block528
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block552
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block576
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block600
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block624
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block648
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block672
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block696
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block720
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block744
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block768
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

theorem all_pairs : Rows 0 783 := (join (join (join (join (join Block000.checked Block024.checked) (join Block048.checked Block072.checked)) (join (join Block096.checked Block120.checked) (join Block144.checked Block168.checked))) (join (join (join Block192.checked Block216.checked) (join Block240.checked Block264.checked)) (join (join Block288.checked Block312.checked) (join Block336.checked Block360.checked)))) (join (join (join (join Block384.checked Block408.checked) (join Block432.checked Block456.checked)) (join (join Block480.checked Block504.checked) (join Block528.checked Block552.checked))) (join (join (join Block576.checked Block600.checked) (join Block624.checked Block648.checked)) (join (join Block672.checked Block696.checked) (join Block720.checked (join Block744.checked Block768.checked))))))

#print axioms all_pairs
run_cmd do
  for ax in ← Lean.collectAxioms ``all_pairs do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
