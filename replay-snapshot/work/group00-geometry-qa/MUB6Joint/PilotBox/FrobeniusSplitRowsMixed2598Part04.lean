import MUB6Joint.PilotBox.FrobeniusRowDataMixed2598
import Lean.Elab.Tactic.Decide

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2598
open FrobeniusRowDataMixed2598

theorem row12 : rowMass 12 = 434414642235295133587230889752725251835212808822408131756229303215744452189979075096624399578072757747562580256287262309613882281514141667552 := by
  change rowWeights midpoint12 width12 = _
  decide +kernel

theorem row13 : rowMass 13 = 1485572292462015831881534537257475018143146053643810313508921835840864825035716187184938706331428290461568865264163795136854316560725163573728 := by
  change rowWeights midpoint13 width13 = _
  decide +kernel

theorem row14 : rowMass 14 = 1114784776685144098699201417667887610415384869562536095975777036299856999252868443702070016680852286647761668007693591160477215127171471373696 := by
  change rowWeights midpoint14 width14 = _
  decide +kernel

end MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2598
