import KernelAtlas.X.SC175.UpperPairs.Rows.Row000
import KernelAtlas.X.SC175.UpperPairs.Rows.Row001
import KernelAtlas.X.SC175.UpperPairs.Rows.Row002
import KernelAtlas.X.SC175.UpperPairs.Rows.Row003
import KernelAtlas.X.SC175.UpperPairs.Rows.Row004
import KernelAtlas.X.SC175.UpperPairs.Rows.Row005
import KernelAtlas.X.SC175.UpperPairs.Rows.Row006
import KernelAtlas.X.SC175.UpperPairs.Rows.Row007
import KernelAtlas.X.SC175.UpperPairs.Rows.Row008
import KernelAtlas.X.SC175.UpperPairs.Rows.Row009
import KernelAtlas.X.SC175.UpperPairs.Rows.Row010
import KernelAtlas.X.SC175.UpperPairs.Rows.Row011
import KernelAtlas.X.SC175.UpperPairs.Rows.Row012
import KernelAtlas.X.SC175.UpperPairs.Rows.Row013
import KernelAtlas.X.SC175.UpperPairs.Rows.Row014
import KernelAtlas.X.SC175.UpperPairs.Rows.Row015
import KernelAtlas.X.SC175.UpperPairs.Rows.Row016
import KernelAtlas.X.SC175.UpperPairs.Rows.Row017
import KernelAtlas.X.SC175.UpperPairs.Rows.Row018
import KernelAtlas.X.SC175.UpperPairs.Rows.Row019
import KernelAtlas.X.SC175.UpperPairs.Rows.Row020
import KernelAtlas.X.SC175.UpperPairs.Rows.Row021
import KernelAtlas.X.SC175.UpperPairs.Rows.Row022
import KernelAtlas.X.SC175.UpperPairs.Rows.Row023

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

/-- This block contains all ascending pairs with first label in [0, 24). -/
theorem Block000.checked : Rows 0 24 :=
  (join (join (join (join Row000.checked (join Row001.checked Row002.checked)) (join Row003.checked (join Row004.checked Row005.checked))) (join (join Row006.checked (join Row007.checked Row008.checked)) (join Row009.checked (join Row010.checked Row011.checked)))) (join (join (join Row012.checked (join Row013.checked Row014.checked)) (join Row015.checked (join Row016.checked Row017.checked))) (join (join Row018.checked (join Row019.checked Row020.checked)) (join Row021.checked (join Row022.checked Row023.checked)))))

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
