import MUB6Joint.Mixed.SelectedTargets.Seeds
import MUB6Joint.Mixed.SelectedTargets.Edge
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.SeedAtlas.Mixed.Selected
def seedTarget (j : Id) (cap : Fin (seedTags j.val).length) : Sum Id (Fin 1) :=
  (seedTags_closed j).cap_target cap
def edgeTarget (cap : Fin edgeTags.length) : Sum Id (Fin 1) :=
  edgeTags_closed.cap_target cap
#print axioms seedTags_closed
#print axioms edgeTags_closed
run_cmd do
  for d in [``seedTags_closed,``edgeTags_closed,``seedTarget,``edgeTarget] do
    for ax in ← Lean.collectAxioms d do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.SeedAtlas.Mixed.Selected
