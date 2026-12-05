import MUB6Joint.PilotBox.FrobeniusRowDataMixed2634
import Lean.Elab.Tactic.Decide

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2634
open FrobeniusRowDataMixed2634

theorem row06 : rowMass 6 = 3412693645017188908023493877354714777140306082353672250496642828156804971866464032840765382116772509937272743004613801144608790252132682792656 := by
  change rowWeights midpoint06 width06 = _
  decide +kernel

theorem row07 : rowMass 7 = 97236047269586749110235765136297659255830459107587470513952951767003035331770997980268813448388512450317976646622002405002800612933017257776 := by
  change rowWeights midpoint07 width07 = _
  decide +kernel

theorem row08 : rowMass 8 = 2109913780261178409763562937607270022926602570286372252444522852088564895603753928516795943082687299452343182188776653624121985003794357829984 := by
  change rowWeights midpoint08 width08 = _
  decide +kernel

end MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2634
