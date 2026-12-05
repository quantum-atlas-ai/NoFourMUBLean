import MUB6Joint.PilotBox.FrobeniusRowDataMixed2634
import Lean.Elab.Tactic.Decide

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2634
open FrobeniusRowDataMixed2634

theorem row00 : rowMass 0 = 7362017203426367023722808192901291656234622415526354803185640386530481503358826331507022497583633103154021412523567766639565787137996329054704 := by
  change rowWeights midpoint00 width00 = _
  decide +kernel

theorem row01 : rowMass 1 = 3301709776275627606694974674685451192079097739167475329958705158112697068608582413764724637421260009399484325382945353557201764715128475950816 := by
  change rowWeights midpoint01 width01 = _
  decide +kernel

theorem row02 : rowMass 2 = 6713506185639500756092318375908046240759789154840708235378516016711259819915007131957506722108557926871299284415962523485434717159261936702496 := by
  change rowWeights midpoint02 width02 = _
  decide +kernel

end MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2634
