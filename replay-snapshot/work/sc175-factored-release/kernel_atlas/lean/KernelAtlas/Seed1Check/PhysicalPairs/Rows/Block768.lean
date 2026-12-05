import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row768
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row769
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row770
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row771
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row772
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row773
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row774
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row775
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row776
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row777
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row778
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row779
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row780
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row781
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row782

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

theorem Block768.checked : Rows 768 783 := (join (join (join Row768.checked (join Row769.checked Row770.checked)) (join (join Row771.checked Row772.checked) (join Row773.checked Row774.checked))) (join (join (join Row775.checked Row776.checked) (join Row777.checked Row778.checked)) (join (join Row779.checked Row780.checked) (join Row781.checked Row782.checked))))

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
