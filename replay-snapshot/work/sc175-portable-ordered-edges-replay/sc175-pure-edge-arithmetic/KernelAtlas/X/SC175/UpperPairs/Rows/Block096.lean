import KernelAtlas.X.SC175.UpperPairs.Rows.Row096
import KernelAtlas.X.SC175.UpperPairs.Rows.Row097
import KernelAtlas.X.SC175.UpperPairs.Rows.Row098
import KernelAtlas.X.SC175.UpperPairs.Rows.Row099
import KernelAtlas.X.SC175.UpperPairs.Rows.Row100
import KernelAtlas.X.SC175.UpperPairs.Rows.Row101
import KernelAtlas.X.SC175.UpperPairs.Rows.Row102
import KernelAtlas.X.SC175.UpperPairs.Rows.Row103
import KernelAtlas.X.SC175.UpperPairs.Rows.Row104
import KernelAtlas.X.SC175.UpperPairs.Rows.Row105
import KernelAtlas.X.SC175.UpperPairs.Rows.Row106
import KernelAtlas.X.SC175.UpperPairs.Rows.Row107
import KernelAtlas.X.SC175.UpperPairs.Rows.Row108
import KernelAtlas.X.SC175.UpperPairs.Rows.Row109
import KernelAtlas.X.SC175.UpperPairs.Rows.Row110
import KernelAtlas.X.SC175.UpperPairs.Rows.Row111
import KernelAtlas.X.SC175.UpperPairs.Rows.Row112
import KernelAtlas.X.SC175.UpperPairs.Rows.Row113
import KernelAtlas.X.SC175.UpperPairs.Rows.Row114
import KernelAtlas.X.SC175.UpperPairs.Rows.Row115
import KernelAtlas.X.SC175.UpperPairs.Rows.Row116
import KernelAtlas.X.SC175.UpperPairs.Rows.Row117
import KernelAtlas.X.SC175.UpperPairs.Rows.Row118
import KernelAtlas.X.SC175.UpperPairs.Rows.Row119

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

/-- This block contains all ascending pairs with first label in [96, 120). -/
theorem Block096.checked : Rows 96 120 :=
  (join (join (join (join Row096.checked (join Row097.checked Row098.checked)) (join Row099.checked (join Row100.checked Row101.checked))) (join (join Row102.checked (join Row103.checked Row104.checked)) (join Row105.checked (join Row106.checked Row107.checked)))) (join (join (join Row108.checked (join Row109.checked Row110.checked)) (join Row111.checked (join Row112.checked Row113.checked))) (join (join Row114.checked (join Row115.checked Row116.checked)) (join Row117.checked (join Row118.checked Row119.checked)))))

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
