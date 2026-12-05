import MUB6Joint.PilotBox.FrobeniusRowDataMixed2598
import Lean.Elab.Tactic.Decide

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2598
open FrobeniusRowDataMixed2598

theorem row09 : rowMass 9 = 1252569572337760718801780549060130524148913342034098187904048855363709936256430393837802033633334791169945970970103709562184466068417337638880 := by
  change rowWeights midpoint09 width09 = _
  decide +kernel

theorem row10 : rowMass 10 = 1932118001548774263216055845290313342696669472469736373358485342602448276039927200299291400713479498706513397657923553301649831570963807307168 := by
  change rowWeights midpoint10 width10 = _
  decide +kernel

theorem row11 : rowMass 11 = 436228502274260345835979248087821322060227074149121331418747931924456327642049856196451826219086106950887052787688316987026027578036841968384 := by
  change rowWeights midpoint11 width11 = _
  decide +kernel

end MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2598
