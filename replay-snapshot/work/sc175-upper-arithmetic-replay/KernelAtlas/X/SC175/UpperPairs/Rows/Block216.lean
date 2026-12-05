import KernelAtlas.X.SC175.UpperPairs.Rows.Row216
import KernelAtlas.X.SC175.UpperPairs.Rows.Row217
import KernelAtlas.X.SC175.UpperPairs.Rows.Row218
import KernelAtlas.X.SC175.UpperPairs.Rows.Row219
import KernelAtlas.X.SC175.UpperPairs.Rows.Row220
import KernelAtlas.X.SC175.UpperPairs.Rows.Row221
import KernelAtlas.X.SC175.UpperPairs.Rows.Row222
import KernelAtlas.X.SC175.UpperPairs.Rows.Row223
import KernelAtlas.X.SC175.UpperPairs.Rows.Row224
import KernelAtlas.X.SC175.UpperPairs.Rows.Row225
import KernelAtlas.X.SC175.UpperPairs.Rows.Row226
import KernelAtlas.X.SC175.UpperPairs.Rows.Row227
import KernelAtlas.X.SC175.UpperPairs.Rows.Row228
import KernelAtlas.X.SC175.UpperPairs.Rows.Row229
import KernelAtlas.X.SC175.UpperPairs.Rows.Row230
import KernelAtlas.X.SC175.UpperPairs.Rows.Row231
import KernelAtlas.X.SC175.UpperPairs.Rows.Row232
import KernelAtlas.X.SC175.UpperPairs.Rows.Row233
import KernelAtlas.X.SC175.UpperPairs.Rows.Row234
import KernelAtlas.X.SC175.UpperPairs.Rows.Row235
import KernelAtlas.X.SC175.UpperPairs.Rows.Row236
import KernelAtlas.X.SC175.UpperPairs.Rows.Row237
import KernelAtlas.X.SC175.UpperPairs.Rows.Row238
import KernelAtlas.X.SC175.UpperPairs.Rows.Row239

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

/-- This block contains all ascending pairs with first label in [216, 240). -/
theorem Block216.checked : Rows 216 240 :=
  (join (join (join (join Row216.checked (join Row217.checked Row218.checked)) (join Row219.checked (join Row220.checked Row221.checked))) (join (join Row222.checked (join Row223.checked Row224.checked)) (join Row225.checked (join Row226.checked Row227.checked)))) (join (join (join Row228.checked (join Row229.checked Row230.checked)) (join Row231.checked (join Row232.checked Row233.checked))) (join (join Row234.checked (join Row235.checked Row236.checked)) (join Row237.checked (join Row238.checked Row239.checked)))))

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
