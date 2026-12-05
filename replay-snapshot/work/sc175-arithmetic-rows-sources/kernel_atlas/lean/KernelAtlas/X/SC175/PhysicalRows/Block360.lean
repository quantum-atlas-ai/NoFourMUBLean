import KernelAtlas.X.SC175.PhysicalRows.Row360
import KernelAtlas.X.SC175.PhysicalRows.Row361
import KernelAtlas.X.SC175.PhysicalRows.Row362
import KernelAtlas.X.SC175.PhysicalRows.Row363
import KernelAtlas.X.SC175.PhysicalRows.Row364
import KernelAtlas.X.SC175.PhysicalRows.Row365
import KernelAtlas.X.SC175.PhysicalRows.Row366
import KernelAtlas.X.SC175.PhysicalRows.Row367
import KernelAtlas.X.SC175.PhysicalRows.Row368
import KernelAtlas.X.SC175.PhysicalRows.Row369
import KernelAtlas.X.SC175.PhysicalRows.Row370
import KernelAtlas.X.SC175.PhysicalRows.Row371
import KernelAtlas.X.SC175.PhysicalRows.Row372
import KernelAtlas.X.SC175.PhysicalRows.Row373
import KernelAtlas.X.SC175.PhysicalRows.Row374
import KernelAtlas.X.SC175.PhysicalRows.Row375
import KernelAtlas.X.SC175.PhysicalRows.Row376
import KernelAtlas.X.SC175.PhysicalRows.Row377
import KernelAtlas.X.SC175.PhysicalRows.Row378
import KernelAtlas.X.SC175.PhysicalRows.Row379
import KernelAtlas.X.SC175.PhysicalRows.Row380
import KernelAtlas.X.SC175.PhysicalRows.Row381
import KernelAtlas.X.SC175.PhysicalRows.Row382
import KernelAtlas.X.SC175.PhysicalRows.Row383

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

/-- All original physical edge rows from label 360 up to label 383. -/
theorem Block360.checked : Rows 360 384 :=
  (join (join (join (join Row360.checked (join Row361.checked Row362.checked)) (join Row363.checked (join Row364.checked Row365.checked))) (join (join Row366.checked (join Row367.checked Row368.checked)) (join Row369.checked (join Row370.checked Row371.checked)))) (join (join (join Row372.checked (join Row373.checked Row374.checked)) (join Row375.checked (join Row376.checked Row377.checked))) (join (join Row378.checked (join Row379.checked Row380.checked)) (join Row381.checked (join Row382.checked Row383.checked)))))

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
