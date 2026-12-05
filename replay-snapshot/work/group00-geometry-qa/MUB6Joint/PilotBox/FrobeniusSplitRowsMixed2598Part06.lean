import MUB6Joint.PilotBox.FrobeniusRowDataMixed2598
import Lean.Elab.Tactic.Decide

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2598
open FrobeniusRowDataMixed2598

theorem row18 : rowMass 18 = 1445935641976207300435288976011031784053402403293853550670693418555341314876574047082737565377924308380170275422450824888479999546864054905520 := by
  change rowWeights midpoint18 width18 = _
  decide +kernel

theorem row19 : rowMass 19 = 68473532221843558760396996556047255430197862388534631674964447833998093529543102041275258767387839330014068950385185453140940216272114337456 := by
  change rowWeights midpoint19 width19 = _
  decide +kernel

theorem row20 : rowMass 20 = 135787713566598781823509032124127494319304045712475328370763448112486399363128192564324382680100642444274087206657424133429918583466913802656 := by
  change rowWeights midpoint20 width20 = _
  decide +kernel

end MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2598
