import MUB6Joint.PilotBox.FrobeniusRowDataMixed2569
import Lean.Elab.Tactic.Decide

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2569
open FrobeniusRowDataMixed2569

theorem row06 : rowMass 6 = 465721160265996209667650784781899917460873477891904382384790771778785071857660663480863451055159517737007768890145533764701536813452827566913264 := by
  change rowWeights midpoint06 width06 = _
  decide +kernel

theorem row07 : rowMass 7 = 258837463627621783537297064250396909719000924431762600197844387505948806123760741237060215194664493678536523532718201806475235572811234074450560 := by
  change rowWeights midpoint07 width07 = _
  decide +kernel

theorem row08 : rowMass 8 = 670419399233122210431806957157985659299061520155173500195716921898075197260662704692452602497324297071058080577252571060168207699107114185142064 := by
  change rowWeights midpoint08 width08 = _
  decide +kernel

end MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2569
