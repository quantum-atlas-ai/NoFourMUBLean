import KernelAtlas.X.SC175.PhysicalRows.Row240
import KernelAtlas.X.SC175.PhysicalRows.Row241
import KernelAtlas.X.SC175.PhysicalRows.Row242
import KernelAtlas.X.SC175.PhysicalRows.Row243
import KernelAtlas.X.SC175.PhysicalRows.Row244
import KernelAtlas.X.SC175.PhysicalRows.Row245
import KernelAtlas.X.SC175.PhysicalRows.Row246
import KernelAtlas.X.SC175.PhysicalRows.Row247
import KernelAtlas.X.SC175.PhysicalRows.Row248
import KernelAtlas.X.SC175.PhysicalRows.Row249
import KernelAtlas.X.SC175.PhysicalRows.Row250
import KernelAtlas.X.SC175.PhysicalRows.Row251
import KernelAtlas.X.SC175.PhysicalRows.Row252
import KernelAtlas.X.SC175.PhysicalRows.Row253
import KernelAtlas.X.SC175.PhysicalRows.Row254
import KernelAtlas.X.SC175.PhysicalRows.Row255
import KernelAtlas.X.SC175.PhysicalRows.Row256
import KernelAtlas.X.SC175.PhysicalRows.Row257
import KernelAtlas.X.SC175.PhysicalRows.Row258
import KernelAtlas.X.SC175.PhysicalRows.Row259
import KernelAtlas.X.SC175.PhysicalRows.Row260
import KernelAtlas.X.SC175.PhysicalRows.Row261
import KernelAtlas.X.SC175.PhysicalRows.Row262
import KernelAtlas.X.SC175.PhysicalRows.Row263

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

/-- All original physical edge rows from label 240 up to label 263. -/
theorem Block240.checked : Rows 240 264 :=
  (join (join (join (join Row240.checked (join Row241.checked Row242.checked)) (join Row243.checked (join Row244.checked Row245.checked))) (join (join Row246.checked (join Row247.checked Row248.checked)) (join Row249.checked (join Row250.checked Row251.checked)))) (join (join (join Row252.checked (join Row253.checked Row254.checked)) (join Row255.checked (join Row256.checked Row257.checked))) (join (join Row258.checked (join Row259.checked Row260.checked)) (join Row261.checked (join Row262.checked Row263.checked)))))

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
