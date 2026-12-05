import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row096
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row097
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row098
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row099
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row100
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row101
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row102
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row103
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row104
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row105
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row106
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row107
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row108
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row109
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row110
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row111
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row112
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row113
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row114
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row115
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row116
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row117
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row118
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row119

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

/-- Physical checks for the relaxed graph at these first label indices. -/
theorem Block096.checked : Rows 96 120 :=
  (join (join (join (join Row096.checked (join Row097.checked Row098.checked)) (join Row099.checked (join Row100.checked Row101.checked))) (join (join Row102.checked (join Row103.checked Row104.checked)) (join Row105.checked (join Row106.checked Row107.checked)))) (join (join (join Row108.checked (join Row109.checked Row110.checked)) (join Row111.checked (join Row112.checked Row113.checked))) (join (join Row114.checked (join Row115.checked Row116.checked)) (join Row117.checked (join Row118.checked Row119.checked)))))

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
