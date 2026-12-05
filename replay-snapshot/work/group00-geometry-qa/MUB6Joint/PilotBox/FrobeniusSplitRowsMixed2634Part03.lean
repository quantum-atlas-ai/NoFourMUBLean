import MUB6Joint.PilotBox.FrobeniusRowDataMixed2634
import Lean.Elab.Tactic.Decide

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2634
open FrobeniusRowDataMixed2634

theorem row09 : rowMass 9 = 103622049227105719546545818608624014226682497996246204947032431759800723872253188394856916747698532994856233051500003117621293225003980963024 := by
  change rowWeights midpoint09 width09 = _
  decide +kernel

theorem row10 : rowMass 10 = 122770655225348924045549742959174044487187665690910087546981490001879831892105386105566368530666330789176971560619383139427890135930184841808 := by
  change rowWeights midpoint10 width10 = _
  decide +kernel

theorem row11 : rowMass 11 = 963566690476497542836824923944506533333257522980520417016676378900380374714810459753012661029149711599276722788525963575540002877760329795952 := by
  change rowWeights midpoint11 width11 = _
  decide +kernel

end MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2634
