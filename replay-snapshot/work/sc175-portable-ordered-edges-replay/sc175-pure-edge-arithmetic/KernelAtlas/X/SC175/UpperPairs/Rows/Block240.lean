import KernelAtlas.X.SC175.UpperPairs.Rows.Row240
import KernelAtlas.X.SC175.UpperPairs.Rows.Row241
import KernelAtlas.X.SC175.UpperPairs.Rows.Row242
import KernelAtlas.X.SC175.UpperPairs.Rows.Row243
import KernelAtlas.X.SC175.UpperPairs.Rows.Row244
import KernelAtlas.X.SC175.UpperPairs.Rows.Row245
import KernelAtlas.X.SC175.UpperPairs.Rows.Row246
import KernelAtlas.X.SC175.UpperPairs.Rows.Row247
import KernelAtlas.X.SC175.UpperPairs.Rows.Row248
import KernelAtlas.X.SC175.UpperPairs.Rows.Row249
import KernelAtlas.X.SC175.UpperPairs.Rows.Row250
import KernelAtlas.X.SC175.UpperPairs.Rows.Row251
import KernelAtlas.X.SC175.UpperPairs.Rows.Row252
import KernelAtlas.X.SC175.UpperPairs.Rows.Row253
import KernelAtlas.X.SC175.UpperPairs.Rows.Row254
import KernelAtlas.X.SC175.UpperPairs.Rows.Row255
import KernelAtlas.X.SC175.UpperPairs.Rows.Row256
import KernelAtlas.X.SC175.UpperPairs.Rows.Row257
import KernelAtlas.X.SC175.UpperPairs.Rows.Row258
import KernelAtlas.X.SC175.UpperPairs.Rows.Row259
import KernelAtlas.X.SC175.UpperPairs.Rows.Row260
import KernelAtlas.X.SC175.UpperPairs.Rows.Row261
import KernelAtlas.X.SC175.UpperPairs.Rows.Row262
import KernelAtlas.X.SC175.UpperPairs.Rows.Row263

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

/-- This block contains all ascending pairs with first label in [240, 264). -/
theorem Block240.checked : Rows 240 264 :=
  (join (join (join (join Row240.checked (join Row241.checked Row242.checked)) (join Row243.checked (join Row244.checked Row245.checked))) (join (join Row246.checked (join Row247.checked Row248.checked)) (join Row249.checked (join Row250.checked Row251.checked)))) (join (join (join Row252.checked (join Row253.checked Row254.checked)) (join Row255.checked (join Row256.checked Row257.checked))) (join (join Row258.checked (join Row259.checked Row260.checked)) (join Row261.checked (join Row262.checked Row263.checked)))))

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
