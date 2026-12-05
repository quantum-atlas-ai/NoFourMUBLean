import KernelAtlas.X.SC175.PhysicalRows.Row096
import KernelAtlas.X.SC175.PhysicalRows.Row097
import KernelAtlas.X.SC175.PhysicalRows.Row098
import KernelAtlas.X.SC175.PhysicalRows.Row099
import KernelAtlas.X.SC175.PhysicalRows.Row100
import KernelAtlas.X.SC175.PhysicalRows.Row101
import KernelAtlas.X.SC175.PhysicalRows.Row102
import KernelAtlas.X.SC175.PhysicalRows.Row103
import KernelAtlas.X.SC175.PhysicalRows.Row104
import KernelAtlas.X.SC175.PhysicalRows.Row105
import KernelAtlas.X.SC175.PhysicalRows.Row106
import KernelAtlas.X.SC175.PhysicalRows.Row107
import KernelAtlas.X.SC175.PhysicalRows.Row108
import KernelAtlas.X.SC175.PhysicalRows.Row109
import KernelAtlas.X.SC175.PhysicalRows.Row110
import KernelAtlas.X.SC175.PhysicalRows.Row111
import KernelAtlas.X.SC175.PhysicalRows.Row112
import KernelAtlas.X.SC175.PhysicalRows.Row113
import KernelAtlas.X.SC175.PhysicalRows.Row114
import KernelAtlas.X.SC175.PhysicalRows.Row115
import KernelAtlas.X.SC175.PhysicalRows.Row116
import KernelAtlas.X.SC175.PhysicalRows.Row117
import KernelAtlas.X.SC175.PhysicalRows.Row118
import KernelAtlas.X.SC175.PhysicalRows.Row119

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

/-- All original physical edge rows from label 96 up to label 119. -/
theorem Block096.checked : Rows 96 120 :=
  (join (join (join (join Row096.checked (join Row097.checked Row098.checked)) (join Row099.checked (join Row100.checked Row101.checked))) (join (join Row102.checked (join Row103.checked Row104.checked)) (join Row105.checked (join Row106.checked Row107.checked)))) (join (join (join Row108.checked (join Row109.checked Row110.checked)) (join Row111.checked (join Row112.checked Row113.checked))) (join (join Row114.checked (join Row115.checked Row116.checked)) (join Row117.checked (join Row118.checked Row119.checked)))))

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
