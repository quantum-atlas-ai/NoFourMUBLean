import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row600
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row601
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row602
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row603
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row604
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row605
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row606
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row607
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row608
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row609
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row610
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row611
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row612
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row613
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row614
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row615
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row616
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row617
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row618
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row619
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row620
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row621
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row622
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row623

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

theorem Block600.checked : Rows 600 624 := (join (join (join (join Row600.checked (join Row601.checked Row602.checked)) (join Row603.checked (join Row604.checked Row605.checked))) (join (join Row606.checked (join Row607.checked Row608.checked)) (join Row609.checked (join Row610.checked Row611.checked)))) (join (join (join Row612.checked (join Row613.checked Row614.checked)) (join Row615.checked (join Row616.checked Row617.checked))) (join (join Row618.checked (join Row619.checked Row620.checked)) (join Row621.checked (join Row622.checked Row623.checked)))))

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
