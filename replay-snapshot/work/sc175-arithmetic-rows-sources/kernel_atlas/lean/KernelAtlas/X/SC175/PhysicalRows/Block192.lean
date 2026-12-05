import KernelAtlas.X.SC175.PhysicalRows.Row192
import KernelAtlas.X.SC175.PhysicalRows.Row193
import KernelAtlas.X.SC175.PhysicalRows.Row194
import KernelAtlas.X.SC175.PhysicalRows.Row195
import KernelAtlas.X.SC175.PhysicalRows.Row196
import KernelAtlas.X.SC175.PhysicalRows.Row197
import KernelAtlas.X.SC175.PhysicalRows.Row198
import KernelAtlas.X.SC175.PhysicalRows.Row199
import KernelAtlas.X.SC175.PhysicalRows.Row200
import KernelAtlas.X.SC175.PhysicalRows.Row201
import KernelAtlas.X.SC175.PhysicalRows.Row202
import KernelAtlas.X.SC175.PhysicalRows.Row203
import KernelAtlas.X.SC175.PhysicalRows.Row204
import KernelAtlas.X.SC175.PhysicalRows.Row205
import KernelAtlas.X.SC175.PhysicalRows.Row206
import KernelAtlas.X.SC175.PhysicalRows.Row207
import KernelAtlas.X.SC175.PhysicalRows.Row208
import KernelAtlas.X.SC175.PhysicalRows.Row209
import KernelAtlas.X.SC175.PhysicalRows.Row210
import KernelAtlas.X.SC175.PhysicalRows.Row211
import KernelAtlas.X.SC175.PhysicalRows.Row212
import KernelAtlas.X.SC175.PhysicalRows.Row213
import KernelAtlas.X.SC175.PhysicalRows.Row214
import KernelAtlas.X.SC175.PhysicalRows.Row215

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

/-- All original physical edge rows from label 192 up to label 215. -/
theorem Block192.checked : Rows 192 216 :=
  (join (join (join (join Row192.checked (join Row193.checked Row194.checked)) (join Row195.checked (join Row196.checked Row197.checked))) (join (join Row198.checked (join Row199.checked Row200.checked)) (join Row201.checked (join Row202.checked Row203.checked)))) (join (join (join Row204.checked (join Row205.checked Row206.checked)) (join Row207.checked (join Row208.checked Row209.checked))) (join (join Row210.checked (join Row211.checked Row212.checked)) (join Row213.checked (join Row214.checked Row215.checked)))))

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
