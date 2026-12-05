import MUB6Joint.PilotBox.FrobeniusRowDataMixed2598
import Lean.Elab.Tactic.Decide

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2598
open FrobeniusRowDataMixed2598

theorem row00 : rowMass 0 = 983909899178993739821823568573826144391668348213264068742144284387058681758177291095417133420114577116795191880899747711268244766810643941360 := by
  change rowWeights midpoint00 width00 = _
  decide +kernel

theorem row01 : rowMass 1 = 54012511904026577854453330589345650089543239640884230585605302721083974801443718800426717090304146368940759207414200961799950834730048641264 := by
  change rowWeights midpoint01 width01 = _
  decide +kernel

theorem row02 : rowMass 2 = 23604333177825666678731472622075159173795374986278889432435664135502603753471119303281903887107508266835126831352086308437886372867429274000 := by
  change rowWeights midpoint02 width02 = _
  decide +kernel

end MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2598
