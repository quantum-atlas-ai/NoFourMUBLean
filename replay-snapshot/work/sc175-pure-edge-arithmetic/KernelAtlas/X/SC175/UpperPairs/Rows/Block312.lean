import KernelAtlas.X.SC175.UpperPairs.Rows.Row312
import KernelAtlas.X.SC175.UpperPairs.Rows.Row313
import KernelAtlas.X.SC175.UpperPairs.Rows.Row314
import KernelAtlas.X.SC175.UpperPairs.Rows.Row315
import KernelAtlas.X.SC175.UpperPairs.Rows.Row316
import KernelAtlas.X.SC175.UpperPairs.Rows.Row317
import KernelAtlas.X.SC175.UpperPairs.Rows.Row318
import KernelAtlas.X.SC175.UpperPairs.Rows.Row319
import KernelAtlas.X.SC175.UpperPairs.Rows.Row320
import KernelAtlas.X.SC175.UpperPairs.Rows.Row321
import KernelAtlas.X.SC175.UpperPairs.Rows.Row322
import KernelAtlas.X.SC175.UpperPairs.Rows.Row323
import KernelAtlas.X.SC175.UpperPairs.Rows.Row324
import KernelAtlas.X.SC175.UpperPairs.Rows.Row325
import KernelAtlas.X.SC175.UpperPairs.Rows.Row326
import KernelAtlas.X.SC175.UpperPairs.Rows.Row327
import KernelAtlas.X.SC175.UpperPairs.Rows.Row328
import KernelAtlas.X.SC175.UpperPairs.Rows.Row329
import KernelAtlas.X.SC175.UpperPairs.Rows.Row330
import KernelAtlas.X.SC175.UpperPairs.Rows.Row331
import KernelAtlas.X.SC175.UpperPairs.Rows.Row332
import KernelAtlas.X.SC175.UpperPairs.Rows.Row333
import KernelAtlas.X.SC175.UpperPairs.Rows.Row334
import KernelAtlas.X.SC175.UpperPairs.Rows.Row335

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

/-- This block contains all ascending pairs with first label in [312, 336). -/
theorem Block312.checked : Rows 312 336 :=
  (join (join (join (join Row312.checked (join Row313.checked Row314.checked)) (join Row315.checked (join Row316.checked Row317.checked))) (join (join Row318.checked (join Row319.checked Row320.checked)) (join Row321.checked (join Row322.checked Row323.checked)))) (join (join (join Row324.checked (join Row325.checked Row326.checked)) (join Row327.checked (join Row328.checked Row329.checked))) (join (join Row330.checked (join Row331.checked Row332.checked)) (join Row333.checked (join Row334.checked Row335.checked)))))

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
