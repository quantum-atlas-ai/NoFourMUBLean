import KernelAtlas.X.SC175.UpperPairs.Rows.Row120
import KernelAtlas.X.SC175.UpperPairs.Rows.Row121
import KernelAtlas.X.SC175.UpperPairs.Rows.Row122
import KernelAtlas.X.SC175.UpperPairs.Rows.Row123
import KernelAtlas.X.SC175.UpperPairs.Rows.Row124
import KernelAtlas.X.SC175.UpperPairs.Rows.Row125
import KernelAtlas.X.SC175.UpperPairs.Rows.Row126
import KernelAtlas.X.SC175.UpperPairs.Rows.Row127
import KernelAtlas.X.SC175.UpperPairs.Rows.Row128
import KernelAtlas.X.SC175.UpperPairs.Rows.Row129
import KernelAtlas.X.SC175.UpperPairs.Rows.Row130
import KernelAtlas.X.SC175.UpperPairs.Rows.Row131
import KernelAtlas.X.SC175.UpperPairs.Rows.Row132
import KernelAtlas.X.SC175.UpperPairs.Rows.Row133
import KernelAtlas.X.SC175.UpperPairs.Rows.Row134
import KernelAtlas.X.SC175.UpperPairs.Rows.Row135
import KernelAtlas.X.SC175.UpperPairs.Rows.Row136
import KernelAtlas.X.SC175.UpperPairs.Rows.Row137
import KernelAtlas.X.SC175.UpperPairs.Rows.Row138
import KernelAtlas.X.SC175.UpperPairs.Rows.Row139
import KernelAtlas.X.SC175.UpperPairs.Rows.Row140
import KernelAtlas.X.SC175.UpperPairs.Rows.Row141
import KernelAtlas.X.SC175.UpperPairs.Rows.Row142
import KernelAtlas.X.SC175.UpperPairs.Rows.Row143

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

/-- This block contains all ascending pairs with first label in [120, 144). -/
theorem Block120.checked : Rows 120 144 :=
  (join (join (join (join Row120.checked (join Row121.checked Row122.checked)) (join Row123.checked (join Row124.checked Row125.checked))) (join (join Row126.checked (join Row127.checked Row128.checked)) (join Row129.checked (join Row130.checked Row131.checked)))) (join (join (join Row132.checked (join Row133.checked Row134.checked)) (join Row135.checked (join Row136.checked Row137.checked))) (join (join Row138.checked (join Row139.checked Row140.checked)) (join Row141.checked (join Row142.checked Row143.checked)))))

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
