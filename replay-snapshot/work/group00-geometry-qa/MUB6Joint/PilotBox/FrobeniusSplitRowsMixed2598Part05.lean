import MUB6Joint.PilotBox.FrobeniusRowDataMixed2598
import Lean.Elab.Tactic.Decide

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2598
open FrobeniusRowDataMixed2598

theorem row15 : rowMass 15 = 235003445104273151896200774280770241677908643202136167233516390090512614683220322839297700055503526335562275730579017488730380461036456533280 := by
  change rowWeights midpoint15 width15 = _
  decide +kernel

theorem row16 : rowMass 16 = 585902014680098915201606957208229711086686307419050197432914569691369899543571361014683470950896207594284946306702242586163686899120560984592 := by
  change rowWeights midpoint16 width16 = _
  decide +kernel

theorem row17 : rowMass 17 = 186362666480438922156639567362822290643273459810653434187919029638697916734080847474440765897700596150610207962370624731401913237722670354672 := by
  change rowWeights midpoint17 width17 = _
  decide +kernel

end MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2598
