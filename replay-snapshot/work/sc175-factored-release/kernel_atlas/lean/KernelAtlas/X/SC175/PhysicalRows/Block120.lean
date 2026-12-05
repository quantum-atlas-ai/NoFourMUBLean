import KernelAtlas.X.SC175.PhysicalRows.Row120
import KernelAtlas.X.SC175.PhysicalRows.Row121
import KernelAtlas.X.SC175.PhysicalRows.Row122
import KernelAtlas.X.SC175.PhysicalRows.Row123
import KernelAtlas.X.SC175.PhysicalRows.Row124
import KernelAtlas.X.SC175.PhysicalRows.Row125
import KernelAtlas.X.SC175.PhysicalRows.Row126
import KernelAtlas.X.SC175.PhysicalRows.Row127
import KernelAtlas.X.SC175.PhysicalRows.Row128
import KernelAtlas.X.SC175.PhysicalRows.Row129
import KernelAtlas.X.SC175.PhysicalRows.Row130
import KernelAtlas.X.SC175.PhysicalRows.Row131
import KernelAtlas.X.SC175.PhysicalRows.Row132
import KernelAtlas.X.SC175.PhysicalRows.Row133
import KernelAtlas.X.SC175.PhysicalRows.Row134
import KernelAtlas.X.SC175.PhysicalRows.Row135
import KernelAtlas.X.SC175.PhysicalRows.Row136
import KernelAtlas.X.SC175.PhysicalRows.Row137
import KernelAtlas.X.SC175.PhysicalRows.Row138
import KernelAtlas.X.SC175.PhysicalRows.Row139
import KernelAtlas.X.SC175.PhysicalRows.Row140
import KernelAtlas.X.SC175.PhysicalRows.Row141
import KernelAtlas.X.SC175.PhysicalRows.Row142
import KernelAtlas.X.SC175.PhysicalRows.Row143

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

/-- All original physical edge rows from label 120 up to label 143. -/
theorem Block120.checked : Rows 120 144 :=
  (join (join (join (join Row120.checked (join Row121.checked Row122.checked)) (join Row123.checked (join Row124.checked Row125.checked))) (join (join Row126.checked (join Row127.checked Row128.checked)) (join Row129.checked (join Row130.checked Row131.checked)))) (join (join (join Row132.checked (join Row133.checked Row134.checked)) (join Row135.checked (join Row136.checked Row137.checked))) (join (join Row138.checked (join Row139.checked Row140.checked)) (join Row141.checked (join Row142.checked Row143.checked)))))

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
