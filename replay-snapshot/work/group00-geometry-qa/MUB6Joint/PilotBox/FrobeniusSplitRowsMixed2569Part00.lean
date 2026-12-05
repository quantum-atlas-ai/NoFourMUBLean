import MUB6Joint.PilotBox.FrobeniusRowDataMixed2569
import Lean.Elab.Tactic.Decide

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2569
open FrobeniusRowDataMixed2569

theorem row00 : rowMass 0 = 75853894237253487355126026231967433217770731201674901921883504470163324853765967577328735424586490405590332269029923958097493646512070848253616 := by
  change rowWeights midpoint00 width00 = _
  decide +kernel

theorem row01 : rowMass 1 = 381854702990663799273083621563095956795898097392799786346726985562894787961326665691075603521633775382857070378550230119641983177119016567223824 := by
  change rowWeights midpoint01 width01 = _
  decide +kernel

theorem row02 : rowMass 2 = 33861918049739156598374601229481486897218769450093678777872407518836793077598376810171577795774513071849297520564415095919186222024771553965136 := by
  change rowWeights midpoint02 width02 = _
  decide +kernel

end MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2569
