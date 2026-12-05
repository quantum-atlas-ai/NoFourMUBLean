import MUB6Joint.PilotBox.FrobeniusRowDataMixed2634
import Lean.Elab.Tactic.Decide

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2634
open FrobeniusRowDataMixed2634

theorem row18 : rowMass 18 = 16815684496857197238503794454754484235986267396384805341775002730853119549923061433168656673986672781461758390819334348931016381415050115684160 := by
  change rowWeights midpoint18 width18 = _
  decide +kernel

theorem row19 : rowMass 19 = 2776055658334180027891129267073294952581891466469123968298029768590614371760975532934722669146753821423585062832363334319383028289662421772224 := by
  change rowWeights midpoint19 width19 = _
  decide +kernel

theorem row20 : rowMass 20 = 3728383871929095155228231078157957608160723891801311444190144166883489403097306741579237988806213198147507728671961009609560138680421416993728 := by
  change rowWeights midpoint20 width20 = _
  decide +kernel

end MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2634
