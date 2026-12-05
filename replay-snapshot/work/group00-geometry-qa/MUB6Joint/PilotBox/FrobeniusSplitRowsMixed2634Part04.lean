import MUB6Joint.PilotBox.FrobeniusRowDataMixed2634
import Lean.Elab.Tactic.Decide

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2634
open FrobeniusRowDataMixed2634

theorem row12 : rowMass 12 = 6044057462062105802097131624330345619886495254685901343754334376942666900902563402528906519904769470806209439312534229144847651942780610518960 := by
  change rowWeights midpoint12 width12 = _
  decide +kernel

theorem row13 : rowMass 13 = 353631293921185803007649590560417359182266474824513838470108658025645664472359513877758596928258270720538864625207143839615342686589686402416 := by
  change rowWeights midpoint13 width13 = _
  decide +kernel

theorem row14 : rowMass 14 = 81450180208557010954742500281418646117055279935956441376767717668080522348989921105194516527600008491511439816464652121278454024862345857408 := by
  change rowWeights midpoint14 width14 = _
  decide +kernel

end MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2634
