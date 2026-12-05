import MUB6Joint.HintOwners
import MUB6Joint.HintTangentData
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
namespace MUB6Joint.Seed0Native.Slab07_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

def hints : List ℕ := [7161997128808770, 6580915588667650, 0, 1623970348233914354, 0, 1877997134576608466, 0, 0, 1920990784243605510, 0, 0, 1, 1, 0, 2148213932096168662, 0, 0, 0, 0, 1, 0, 1353844742494404614, 1078923061604335622, 2190916129569918982, 1893881086861758470, 2199088086786412550, 1442730132883107966, 0, 0, 0, 1, 1, 2748985027092762630, 1, 0, 2397985566847874266, 1, 2616589450782090314, 0, 0, 4610226645870494494, 3906784722544166650, 0, 0, 0, 1112450678350575050, 0, 5941533798366034, 0, 2657792279946203814, 3405878000774172806, 0, 1956149421975918594, 2658895398331152034, 1351862736546180150, 0, 0, 0, 4197359744379105622, 0, 51935423867580414, 8326445338749666, 0, 0, 7896231223151702, 476321638890319078, 222973449010683902]

set_option maxHeartbeats 0 in
/-- Complete integer check of one sub-slab at the exact published seed-zero input. -/
theorem checked : subL cfg t2cfg MUB6Joint.HintOwners.hinted T1_7 T2_4 L3 L4 L5 hints = true := by
  decide +kernel

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end MUB6Joint.Seed0Native.Slab07_04
