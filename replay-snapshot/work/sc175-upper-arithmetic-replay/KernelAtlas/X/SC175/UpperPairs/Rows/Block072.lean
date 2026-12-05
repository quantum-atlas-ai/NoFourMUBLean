import KernelAtlas.X.SC175.UpperPairs.Rows.Row072
import KernelAtlas.X.SC175.UpperPairs.Rows.Row073
import KernelAtlas.X.SC175.UpperPairs.Rows.Row074
import KernelAtlas.X.SC175.UpperPairs.Rows.Row075
import KernelAtlas.X.SC175.UpperPairs.Rows.Row076
import KernelAtlas.X.SC175.UpperPairs.Rows.Row077
import KernelAtlas.X.SC175.UpperPairs.Rows.Row078
import KernelAtlas.X.SC175.UpperPairs.Rows.Row079
import KernelAtlas.X.SC175.UpperPairs.Rows.Row080
import KernelAtlas.X.SC175.UpperPairs.Rows.Row081
import KernelAtlas.X.SC175.UpperPairs.Rows.Row082
import KernelAtlas.X.SC175.UpperPairs.Rows.Row083
import KernelAtlas.X.SC175.UpperPairs.Rows.Row084
import KernelAtlas.X.SC175.UpperPairs.Rows.Row085
import KernelAtlas.X.SC175.UpperPairs.Rows.Row086
import KernelAtlas.X.SC175.UpperPairs.Rows.Row087
import KernelAtlas.X.SC175.UpperPairs.Rows.Row088
import KernelAtlas.X.SC175.UpperPairs.Rows.Row089
import KernelAtlas.X.SC175.UpperPairs.Rows.Row090
import KernelAtlas.X.SC175.UpperPairs.Rows.Row091
import KernelAtlas.X.SC175.UpperPairs.Rows.Row092
import KernelAtlas.X.SC175.UpperPairs.Rows.Row093
import KernelAtlas.X.SC175.UpperPairs.Rows.Row094
import KernelAtlas.X.SC175.UpperPairs.Rows.Row095

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

/-- This block contains all ascending pairs with first label in [72, 96). -/
theorem Block072.checked : Rows 72 96 :=
  (join (join (join (join Row072.checked (join Row073.checked Row074.checked)) (join Row075.checked (join Row076.checked Row077.checked))) (join (join Row078.checked (join Row079.checked Row080.checked)) (join Row081.checked (join Row082.checked Row083.checked)))) (join (join (join Row084.checked (join Row085.checked Row086.checked)) (join Row087.checked (join Row088.checked Row089.checked))) (join (join Row090.checked (join Row091.checked Row092.checked)) (join Row093.checked (join Row094.checked Row095.checked)))))

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
