import KernelAtlas.X.SC175.UpperPairs.Rows.Row024
import KernelAtlas.X.SC175.UpperPairs.Rows.Row025
import KernelAtlas.X.SC175.UpperPairs.Rows.Row026
import KernelAtlas.X.SC175.UpperPairs.Rows.Row027
import KernelAtlas.X.SC175.UpperPairs.Rows.Row028
import KernelAtlas.X.SC175.UpperPairs.Rows.Row029
import KernelAtlas.X.SC175.UpperPairs.Rows.Row030
import KernelAtlas.X.SC175.UpperPairs.Rows.Row031
import KernelAtlas.X.SC175.UpperPairs.Rows.Row032
import KernelAtlas.X.SC175.UpperPairs.Rows.Row033
import KernelAtlas.X.SC175.UpperPairs.Rows.Row034
import KernelAtlas.X.SC175.UpperPairs.Rows.Row035
import KernelAtlas.X.SC175.UpperPairs.Rows.Row036
import KernelAtlas.X.SC175.UpperPairs.Rows.Row037
import KernelAtlas.X.SC175.UpperPairs.Rows.Row038
import KernelAtlas.X.SC175.UpperPairs.Rows.Row039
import KernelAtlas.X.SC175.UpperPairs.Rows.Row040
import KernelAtlas.X.SC175.UpperPairs.Rows.Row041
import KernelAtlas.X.SC175.UpperPairs.Rows.Row042
import KernelAtlas.X.SC175.UpperPairs.Rows.Row043
import KernelAtlas.X.SC175.UpperPairs.Rows.Row044
import KernelAtlas.X.SC175.UpperPairs.Rows.Row045
import KernelAtlas.X.SC175.UpperPairs.Rows.Row046
import KernelAtlas.X.SC175.UpperPairs.Rows.Row047

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

/-- This block contains all ascending pairs with first label in [24, 48). -/
theorem Block024.checked : Rows 24 48 :=
  (join (join (join (join Row024.checked (join Row025.checked Row026.checked)) (join Row027.checked (join Row028.checked Row029.checked))) (join (join Row030.checked (join Row031.checked Row032.checked)) (join Row033.checked (join Row034.checked Row035.checked)))) (join (join (join Row036.checked (join Row037.checked Row038.checked)) (join Row039.checked (join Row040.checked Row041.checked))) (join (join Row042.checked (join Row043.checked Row044.checked)) (join Row045.checked (join Row046.checked Row047.checked)))))

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
