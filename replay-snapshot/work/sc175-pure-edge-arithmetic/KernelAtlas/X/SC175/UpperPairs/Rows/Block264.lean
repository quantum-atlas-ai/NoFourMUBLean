import KernelAtlas.X.SC175.UpperPairs.Rows.Row264
import KernelAtlas.X.SC175.UpperPairs.Rows.Row265
import KernelAtlas.X.SC175.UpperPairs.Rows.Row266
import KernelAtlas.X.SC175.UpperPairs.Rows.Row267
import KernelAtlas.X.SC175.UpperPairs.Rows.Row268
import KernelAtlas.X.SC175.UpperPairs.Rows.Row269
import KernelAtlas.X.SC175.UpperPairs.Rows.Row270
import KernelAtlas.X.SC175.UpperPairs.Rows.Row271
import KernelAtlas.X.SC175.UpperPairs.Rows.Row272
import KernelAtlas.X.SC175.UpperPairs.Rows.Row273
import KernelAtlas.X.SC175.UpperPairs.Rows.Row274
import KernelAtlas.X.SC175.UpperPairs.Rows.Row275
import KernelAtlas.X.SC175.UpperPairs.Rows.Row276
import KernelAtlas.X.SC175.UpperPairs.Rows.Row277
import KernelAtlas.X.SC175.UpperPairs.Rows.Row278
import KernelAtlas.X.SC175.UpperPairs.Rows.Row279
import KernelAtlas.X.SC175.UpperPairs.Rows.Row280
import KernelAtlas.X.SC175.UpperPairs.Rows.Row281
import KernelAtlas.X.SC175.UpperPairs.Rows.Row282
import KernelAtlas.X.SC175.UpperPairs.Rows.Row283
import KernelAtlas.X.SC175.UpperPairs.Rows.Row284
import KernelAtlas.X.SC175.UpperPairs.Rows.Row285
import KernelAtlas.X.SC175.UpperPairs.Rows.Row286
import KernelAtlas.X.SC175.UpperPairs.Rows.Row287

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

/-- This block contains all ascending pairs with first label in [264, 288). -/
theorem Block264.checked : Rows 264 288 :=
  (join (join (join (join Row264.checked (join Row265.checked Row266.checked)) (join Row267.checked (join Row268.checked Row269.checked))) (join (join Row270.checked (join Row271.checked Row272.checked)) (join Row273.checked (join Row274.checked Row275.checked)))) (join (join (join Row276.checked (join Row277.checked Row278.checked)) (join Row279.checked (join Row280.checked Row281.checked))) (join (join Row282.checked (join Row283.checked Row284.checked)) (join Row285.checked (join Row286.checked Row287.checked)))))

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
