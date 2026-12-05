import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row240
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row241
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row242
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row243
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row244
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row245
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row246
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row247
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row248
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row249
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row250
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row251
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row252
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row253
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row254
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row255
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row256
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row257
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row258
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row259
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row260
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row261
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row262
import KernelAtlas.X.SC175.ColorRelaxation.Rows.Row263

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

/-- Physical checks for the relaxed graph at these first label indices. -/
theorem Block240.checked : Rows 240 264 :=
  (join (join (join (join Row240.checked (join Row241.checked Row242.checked)) (join Row243.checked (join Row244.checked Row245.checked))) (join (join Row246.checked (join Row247.checked Row248.checked)) (join Row249.checked (join Row250.checked Row251.checked)))) (join (join (join Row252.checked (join Row253.checked Row254.checked)) (join Row255.checked (join Row256.checked Row257.checked))) (join (join Row258.checked (join Row259.checked Row260.checked)) (join Row261.checked (join Row262.checked Row263.checked)))))

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
