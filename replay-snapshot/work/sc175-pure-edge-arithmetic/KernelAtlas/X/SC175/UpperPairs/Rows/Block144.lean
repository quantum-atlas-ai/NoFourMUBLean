import KernelAtlas.X.SC175.UpperPairs.Rows.Row144
import KernelAtlas.X.SC175.UpperPairs.Rows.Row145
import KernelAtlas.X.SC175.UpperPairs.Rows.Row146
import KernelAtlas.X.SC175.UpperPairs.Rows.Row147
import KernelAtlas.X.SC175.UpperPairs.Rows.Row148
import KernelAtlas.X.SC175.UpperPairs.Rows.Row149
import KernelAtlas.X.SC175.UpperPairs.Rows.Row150
import KernelAtlas.X.SC175.UpperPairs.Rows.Row151
import KernelAtlas.X.SC175.UpperPairs.Rows.Row152
import KernelAtlas.X.SC175.UpperPairs.Rows.Row153
import KernelAtlas.X.SC175.UpperPairs.Rows.Row154
import KernelAtlas.X.SC175.UpperPairs.Rows.Row155
import KernelAtlas.X.SC175.UpperPairs.Rows.Row156
import KernelAtlas.X.SC175.UpperPairs.Rows.Row157
import KernelAtlas.X.SC175.UpperPairs.Rows.Row158
import KernelAtlas.X.SC175.UpperPairs.Rows.Row159
import KernelAtlas.X.SC175.UpperPairs.Rows.Row160
import KernelAtlas.X.SC175.UpperPairs.Rows.Row161
import KernelAtlas.X.SC175.UpperPairs.Rows.Row162
import KernelAtlas.X.SC175.UpperPairs.Rows.Row163
import KernelAtlas.X.SC175.UpperPairs.Rows.Row164
import KernelAtlas.X.SC175.UpperPairs.Rows.Row165
import KernelAtlas.X.SC175.UpperPairs.Rows.Row166
import KernelAtlas.X.SC175.UpperPairs.Rows.Row167

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

/-- This block contains all ascending pairs with first label in [144, 168). -/
theorem Block144.checked : Rows 144 168 :=
  (join (join (join (join Row144.checked (join Row145.checked Row146.checked)) (join Row147.checked (join Row148.checked Row149.checked))) (join (join Row150.checked (join Row151.checked Row152.checked)) (join Row153.checked (join Row154.checked Row155.checked)))) (join (join (join Row156.checked (join Row157.checked Row158.checked)) (join Row159.checked (join Row160.checked Row161.checked))) (join (join Row162.checked (join Row163.checked Row164.checked)) (join Row165.checked (join Row166.checked Row167.checked)))))

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
