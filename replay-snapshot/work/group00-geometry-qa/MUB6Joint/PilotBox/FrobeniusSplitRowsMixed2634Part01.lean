import MUB6Joint.PilotBox.FrobeniusRowDataMixed2634
import Lean.Elab.Tactic.Decide

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2634
open FrobeniusRowDataMixed2634

theorem row03 : rowMass 3 = 2158620379976372759603989391596171416617969092102363741682476291185777205683188939597904901395983078085615003507412556251845343068399633054768 := by
  change rowWeights midpoint03 width03 = _
  decide +kernel

theorem row04 : rowMass 4 = 42054867748426056504732682712511788620643105873953288101338887189385407613841574017925925693479497854881715175986079776532849628919756851438464 := by
  change rowWeights midpoint04 width04 = _
  decide +kernel

theorem row05 : rowMass 5 = 948305243341286513744929124482901682906220261467720853208244052517230800273535813282675853223366579724210885979530300302143296251174128116176 := by
  change rowWeights midpoint05 width05 = _
  decide +kernel

end MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2634
