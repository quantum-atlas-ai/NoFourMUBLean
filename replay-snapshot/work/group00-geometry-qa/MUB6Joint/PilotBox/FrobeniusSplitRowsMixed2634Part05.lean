import MUB6Joint.PilotBox.FrobeniusRowDataMixed2634
import Lean.Elab.Tactic.Decide

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2634
open FrobeniusRowDataMixed2634

theorem row15 : rowMass 15 = 3712647817785023037555816808917917261299230061145006082559221300776560330603133845509155559857260994689078663350451774601789493025570342554816 := by
  change rowWeights midpoint15 width15 = _
  decide +kernel

theorem row16 : rowMass 16 = 48558364261123894101178315699427370838942860148680512579175323361096952796404637832556609276667854912232079389894727252218285391979354725905280 := by
  change rowWeights midpoint16 width16 = _
  decide +kernel

theorem row17 : rowMass 17 = 1216383425133769962555177174747464726572909385647732147422928701136418244074304909970745527236328795745729619750114677024111311687638607164480 := by
  change rowWeights midpoint17 width17 = _
  decide +kernel

end MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2634
