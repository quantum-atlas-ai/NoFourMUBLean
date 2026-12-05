import MUB6Joint.PilotBox.FrobeniusRowDataMixed2598
import Lean.Elab.Tactic.Decide

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2598
open FrobeniusRowDataMixed2598

theorem row03 : rowMass 3 = 5106699334026847945014363254045448594282826375128550862473898884350315146994107143470447118759280011138852587283361496078489644137889322987888 := by
  change rowWeights midpoint03 width03 = _
  decide +kernel

theorem row04 : rowMass 4 = 75425613784633127673634604124802948498956937180260457845888166424567219483365783189912716779432208666718031554105770366102930368601731270112 := by
  change rowWeights midpoint04 width04 = _
  decide +kernel

theorem row05 : rowMass 5 = 13964295855908151535140856554576027745342026583443120461414129410211350081548299151516810730298994782831552540962979995443041404493909896992 := by
  change rowWeights midpoint05 width05 = _
  decide +kernel

end MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2598
