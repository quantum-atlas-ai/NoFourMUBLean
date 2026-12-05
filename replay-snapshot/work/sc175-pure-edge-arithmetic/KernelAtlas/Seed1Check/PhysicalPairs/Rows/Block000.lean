import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row000
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row001
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row002
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row003
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row004
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row005
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row006
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row007
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row008
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row009
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row010
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row011
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row012
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row013
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row014
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row015
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row016
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row017
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row018
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row019
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row020
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row021
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row022
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row023

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

theorem Block000.checked : Rows 0 24 := (join (join (join (join Row000.checked (join Row001.checked Row002.checked)) (join Row003.checked (join Row004.checked Row005.checked))) (join (join Row006.checked (join Row007.checked Row008.checked)) (join Row009.checked (join Row010.checked Row011.checked)))) (join (join (join Row012.checked (join Row013.checked Row014.checked)) (join Row015.checked (join Row016.checked Row017.checked))) (join (join Row018.checked (join Row019.checked Row020.checked)) (join Row021.checked (join Row022.checked Row023.checked)))))

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
