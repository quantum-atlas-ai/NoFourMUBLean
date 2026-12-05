import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row000
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row001
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row002
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row003
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row004
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row005
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row006
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row007
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row008
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row009
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row010
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row011
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row012
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row013
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row014
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row015
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row016
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row017
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row018
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row019
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row020
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row021
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row022
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row023

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

/-- Physical checks for the relaxed graph at these first label indices. -/
theorem Block000.checked : Rows 0 24 :=
  (join (join (join (join Row000.checked (join Row001.checked Row002.checked)) (join Row003.checked (join Row004.checked Row005.checked))) (join (join Row006.checked (join Row007.checked Row008.checked)) (join Row009.checked (join Row010.checked Row011.checked)))) (join (join (join Row012.checked (join Row013.checked Row014.checked)) (join Row015.checked (join Row016.checked Row017.checked))) (join (join Row018.checked (join Row019.checked Row020.checked)) (join Row021.checked (join Row022.checked Row023.checked)))))

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
