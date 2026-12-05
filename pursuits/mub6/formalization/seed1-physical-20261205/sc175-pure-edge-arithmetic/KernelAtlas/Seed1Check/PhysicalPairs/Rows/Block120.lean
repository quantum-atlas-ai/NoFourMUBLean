import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row120
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row121
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row122
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row123
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row124
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row125
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row126
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row127
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row128
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row129
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row130
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row131
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row132
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row133
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row134
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row135
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row136
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row137
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row138
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row139
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row140
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row141
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row142
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row143

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

theorem Block120.checked : Rows 120 144 := (join (join (join (join Row120.checked (join Row121.checked Row122.checked)) (join Row123.checked (join Row124.checked Row125.checked))) (join (join Row126.checked (join Row127.checked Row128.checked)) (join Row129.checked (join Row130.checked Row131.checked)))) (join (join (join Row132.checked (join Row133.checked Row134.checked)) (join Row135.checked (join Row136.checked Row137.checked))) (join (join Row138.checked (join Row139.checked Row140.checked)) (join Row141.checked (join Row142.checked Row143.checked)))))

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
