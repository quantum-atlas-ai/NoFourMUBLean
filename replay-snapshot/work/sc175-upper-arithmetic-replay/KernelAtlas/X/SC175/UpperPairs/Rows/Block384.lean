import KernelAtlas.X.SC175.UpperPairs.Rows.Row384
import KernelAtlas.X.SC175.UpperPairs.Rows.Row385
import KernelAtlas.X.SC175.UpperPairs.Rows.Row386
import KernelAtlas.X.SC175.UpperPairs.Rows.Row387
import KernelAtlas.X.SC175.UpperPairs.Rows.Row388
import KernelAtlas.X.SC175.UpperPairs.Rows.Row389
import KernelAtlas.X.SC175.UpperPairs.Rows.Row390
import KernelAtlas.X.SC175.UpperPairs.Rows.Row391
import KernelAtlas.X.SC175.UpperPairs.Rows.Row392
import KernelAtlas.X.SC175.UpperPairs.Rows.Row393
import KernelAtlas.X.SC175.UpperPairs.Rows.Row394
import KernelAtlas.X.SC175.UpperPairs.Rows.Row395
import KernelAtlas.X.SC175.UpperPairs.Rows.Row396
import KernelAtlas.X.SC175.UpperPairs.Rows.Row397
import KernelAtlas.X.SC175.UpperPairs.Rows.Row398
import KernelAtlas.X.SC175.UpperPairs.Rows.Row399
import KernelAtlas.X.SC175.UpperPairs.Rows.Row400
import KernelAtlas.X.SC175.UpperPairs.Rows.Row401
import KernelAtlas.X.SC175.UpperPairs.Rows.Row402
import KernelAtlas.X.SC175.UpperPairs.Rows.Row403
import KernelAtlas.X.SC175.UpperPairs.Rows.Row404
import KernelAtlas.X.SC175.UpperPairs.Rows.Row405
import KernelAtlas.X.SC175.UpperPairs.Rows.Row406
import KernelAtlas.X.SC175.UpperPairs.Rows.Row407

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

/-- This block contains all ascending pairs with first label in [384, 408). -/
theorem Block384.checked : Rows 384 408 :=
  (join (join (join (join Row384.checked (join Row385.checked Row386.checked)) (join Row387.checked (join Row388.checked Row389.checked))) (join (join Row390.checked (join Row391.checked Row392.checked)) (join Row393.checked (join Row394.checked Row395.checked)))) (join (join (join Row396.checked (join Row397.checked Row398.checked)) (join Row399.checked (join Row400.checked Row401.checked))) (join (join Row402.checked (join Row403.checked Row404.checked)) (join Row405.checked (join Row406.checked Row407.checked)))))

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
