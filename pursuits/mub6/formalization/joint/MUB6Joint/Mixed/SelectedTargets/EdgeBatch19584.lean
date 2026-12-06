import MUB6Joint.Mixed.SelectedTargets.Core

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.SeedAtlas.Mixed.Selected
def edgeTags19584 : List CapTag := [⟨1617, .T1, 2687⟩, ⟨1078, .T1, 2687⟩, ⟨4823, .T1, 2719⟩, ⟨722, .T1, 2687⟩, ⟨7646, .T1, 2685⟩, ⟨9103, .T1, 2690⟩, ⟨2416, .T1, 2634⟩, ⟨14317, .T1, 2690⟩, ⟨7387, .T1, 2634⟩, ⟨13517, .T1, 2346⟩, ⟨6344, .T1, 2687⟩, ⟨682, .T1, 2688⟩, ⟨12208, .T1, 2346⟩, ⟨2973, .T1, 2634⟩, ⟨9534, .T1, 2517⟩, ⟨5228, .T1, 2690⟩, ⟨3335, .T1, 2517⟩, ⟨6660, .T1, 2517⟩, ⟨7943, .T1, 2717⟩, ⟨13219, .T1, 2685⟩, ⟨5622, .T1, 2670⟩, ⟨4588, .T1, 2670⟩, ⟨10600, .T1, 2719⟩, ⟨1146, .T1, 2719⟩, ⟨4548, .T1, 2711⟩, ⟨2632, .T1, 2517⟩, ⟨7863, .T1, 2685⟩]
theorem edgeTags19584_closed : RowClosed edgeTags19584 := by decide +kernel

end NoFourMUBs.SeedAtlas.Mixed.Selected
