import MUB6Joint.PilotBox.FrobeniusRowDataMixed2598
import Lean.Elab.Tactic.Decide

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2598
open FrobeniusRowDataMixed2598

theorem row06 : rowMass 6 = 1042647383106424690779474303560028964745251098449961945826515891674835719873158889619282201655815092046016460208321862465402032349712423157360 := by
  change rowWeights midpoint06 width06 = _
  decide +kernel

theorem row07 : rowMass 7 = 33161008262320025913885055186552315784350755467407530112476530672394717197918317118648354510512020752635336448714199909175804290029687799456 := by
  change rowWeights midpoint07 width07 = _
  decide +kernel

theorem row08 : rowMass 8 = 4801440987006398533030389767734368320044229078722934394138941325598431122141183893640301154855479870235639842630854121391996022496304174137024 := by
  change rowWeights midpoint08 width08 = _
  decide +kernel

end MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2598
