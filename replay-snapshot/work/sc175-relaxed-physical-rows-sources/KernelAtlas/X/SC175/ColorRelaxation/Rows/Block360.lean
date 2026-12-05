import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row360
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row361
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row362
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row363
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row364
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row365
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row366
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row367
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row368
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row369
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row370
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row371
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row372
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row373
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row374
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row375
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row376
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row377
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row378
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row379
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row380
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row381
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row382
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row383

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

/-- Physical checks for the relaxed graph at these first label indices. -/
theorem Block360.checked : Rows 360 384 :=
  (join (join (join (join Row360.checked (join Row361.checked Row362.checked)) (join Row363.checked (join Row364.checked Row365.checked))) (join (join Row366.checked (join Row367.checked Row368.checked)) (join Row369.checked (join Row370.checked Row371.checked)))) (join (join (join Row372.checked (join Row373.checked Row374.checked)) (join Row375.checked (join Row376.checked Row377.checked))) (join (join Row378.checked (join Row379.checked Row380.checked)) (join Row381.checked (join Row382.checked Row383.checked)))))

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
