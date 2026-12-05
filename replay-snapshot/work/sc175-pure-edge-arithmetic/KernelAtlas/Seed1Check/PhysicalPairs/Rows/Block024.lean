import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row024
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row025
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row026
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row027
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row028
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row029
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row030
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row031
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row032
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row033
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row034
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row035
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row036
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row037
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row038
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row039
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row040
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row041
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row042
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row043
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row044
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row045
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row046
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row047

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

theorem Block024.checked : Rows 24 48 := (join (join (join (join Row024.checked (join Row025.checked Row026.checked)) (join Row027.checked (join Row028.checked Row029.checked))) (join (join Row030.checked (join Row031.checked Row032.checked)) (join Row033.checked (join Row034.checked Row035.checked)))) (join (join (join Row036.checked (join Row037.checked Row038.checked)) (join Row039.checked (join Row040.checked Row041.checked))) (join (join Row042.checked (join Row043.checked Row044.checked)) (join Row045.checked (join Row046.checked Row047.checked)))))

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
