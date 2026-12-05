import KernelAtlas.X.SC175.UpperPairs.Rows.Row048
import KernelAtlas.X.SC175.UpperPairs.Rows.Row049
import KernelAtlas.X.SC175.UpperPairs.Rows.Row050
import KernelAtlas.X.SC175.UpperPairs.Rows.Row051
import KernelAtlas.X.SC175.UpperPairs.Rows.Row052
import KernelAtlas.X.SC175.UpperPairs.Rows.Row053
import KernelAtlas.X.SC175.UpperPairs.Rows.Row054
import KernelAtlas.X.SC175.UpperPairs.Rows.Row055
import KernelAtlas.X.SC175.UpperPairs.Rows.Row056
import KernelAtlas.X.SC175.UpperPairs.Rows.Row057
import KernelAtlas.X.SC175.UpperPairs.Rows.Row058
import KernelAtlas.X.SC175.UpperPairs.Rows.Row059
import KernelAtlas.X.SC175.UpperPairs.Rows.Row060
import KernelAtlas.X.SC175.UpperPairs.Rows.Row061
import KernelAtlas.X.SC175.UpperPairs.Rows.Row062
import KernelAtlas.X.SC175.UpperPairs.Rows.Row063
import KernelAtlas.X.SC175.UpperPairs.Rows.Row064
import KernelAtlas.X.SC175.UpperPairs.Rows.Row065
import KernelAtlas.X.SC175.UpperPairs.Rows.Row066
import KernelAtlas.X.SC175.UpperPairs.Rows.Row067
import KernelAtlas.X.SC175.UpperPairs.Rows.Row068
import KernelAtlas.X.SC175.UpperPairs.Rows.Row069
import KernelAtlas.X.SC175.UpperPairs.Rows.Row070
import KernelAtlas.X.SC175.UpperPairs.Rows.Row071

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

/-- This block contains all ascending pairs with first label in [48, 72). -/
theorem Block048.checked : Rows 48 72 :=
  (join (join (join (join Row048.checked (join Row049.checked Row050.checked)) (join Row051.checked (join Row052.checked Row053.checked))) (join (join Row054.checked (join Row055.checked Row056.checked)) (join Row057.checked (join Row058.checked Row059.checked)))) (join (join (join Row060.checked (join Row061.checked Row062.checked)) (join Row063.checked (join Row064.checked Row065.checked))) (join (join Row066.checked (join Row067.checked Row068.checked)) (join Row069.checked (join Row070.checked Row071.checked)))))

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
