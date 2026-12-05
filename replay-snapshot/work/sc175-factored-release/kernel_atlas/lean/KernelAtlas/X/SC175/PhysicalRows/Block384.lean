import KernelAtlas.X.SC175.PhysicalRows.Row384
import KernelAtlas.X.SC175.PhysicalRows.Row385
import KernelAtlas.X.SC175.PhysicalRows.Row386
import KernelAtlas.X.SC175.PhysicalRows.Row387
import KernelAtlas.X.SC175.PhysicalRows.Row388
import KernelAtlas.X.SC175.PhysicalRows.Row389
import KernelAtlas.X.SC175.PhysicalRows.Row390
import KernelAtlas.X.SC175.PhysicalRows.Row391
import KernelAtlas.X.SC175.PhysicalRows.Row392
import KernelAtlas.X.SC175.PhysicalRows.Row393
import KernelAtlas.X.SC175.PhysicalRows.Row394
import KernelAtlas.X.SC175.PhysicalRows.Row395
import KernelAtlas.X.SC175.PhysicalRows.Row396
import KernelAtlas.X.SC175.PhysicalRows.Row397
import KernelAtlas.X.SC175.PhysicalRows.Row398
import KernelAtlas.X.SC175.PhysicalRows.Row399
import KernelAtlas.X.SC175.PhysicalRows.Row400
import KernelAtlas.X.SC175.PhysicalRows.Row401
import KernelAtlas.X.SC175.PhysicalRows.Row402
import KernelAtlas.X.SC175.PhysicalRows.Row403
import KernelAtlas.X.SC175.PhysicalRows.Row404
import KernelAtlas.X.SC175.PhysicalRows.Row405
import KernelAtlas.X.SC175.PhysicalRows.Row406
import KernelAtlas.X.SC175.PhysicalRows.Row407

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

/-- All original physical edge rows from label 384 up to label 407. -/
theorem Block384.checked : Rows 384 408 :=
  (join (join (join (join Row384.checked (join Row385.checked Row386.checked)) (join Row387.checked (join Row388.checked Row389.checked))) (join (join Row390.checked (join Row391.checked Row392.checked)) (join Row393.checked (join Row394.checked Row395.checked)))) (join (join (join Row396.checked (join Row397.checked Row398.checked)) (join Row399.checked (join Row400.checked Row401.checked))) (join (join Row402.checked (join Row403.checked Row404.checked)) (join Row405.checked (join Row406.checked Row407.checked)))))

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
