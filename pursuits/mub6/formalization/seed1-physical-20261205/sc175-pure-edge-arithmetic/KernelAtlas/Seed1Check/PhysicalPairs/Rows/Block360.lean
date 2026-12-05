import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row360
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row361
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row362
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row363
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row364
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row365
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row366
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row367
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row368
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row369
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row370
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row371
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row372
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row373
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row374
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row375
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row376
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row377
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row378
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row379
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row380
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row381
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row382
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row383

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

theorem Block360.checked : Rows 360 384 := (join (join (join (join Row360.checked (join Row361.checked Row362.checked)) (join Row363.checked (join Row364.checked Row365.checked))) (join (join Row366.checked (join Row367.checked Row368.checked)) (join Row369.checked (join Row370.checked Row371.checked)))) (join (join (join Row372.checked (join Row373.checked Row374.checked)) (join Row375.checked (join Row376.checked Row377.checked))) (join (join Row378.checked (join Row379.checked Row380.checked)) (join Row381.checked (join Row382.checked Row383.checked)))))

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
