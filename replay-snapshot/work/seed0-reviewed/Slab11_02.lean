import MUB6Joint.HintOwners
import MUB6Joint.HintTangentData
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
namespace MUB6Joint.Seed0Native.Slab11_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

def hints : List ℕ := [0, 0, 0, 0, 1486090832250637158, 3083016418012940530, 6617876192849342, 185793938667261950, 21, 3243689877542541522, 3688456045311711178, 3190399198938310538, 1738389340252399050, 0, 1957468348384025282, 2001502585580305258, 4202041693442143214, 3463275811852445314, 4337045602403353374, 3743520394580935738, 9, 9, 0, 9, 0, 1830383391578573714, 2839286412764259618, 13, 1623165031725550774, 0, 4608227721328144994, 3386713656039000682, 0, 3440757040528927426, 3404728415434246842, 0, 3984298786632514694, 0, 0, 7250209004855006, 21, 4608525289823754034, 17, 0, 0, 4346482396474903614, 0, 3242598227772025594, 4021721615218682902, 3386713699340471034, 0, 0, 2109798302017920374]

set_option maxHeartbeats 0 in
/-- Complete integer check of one sub-slab at the exact published seed-zero input. -/
theorem checked : subL cfg t2cfg MUB6Joint.HintOwners.hinted T1_11 T2_2 L3 L4 L5 hints = true := by
  decide +kernel

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end MUB6Joint.Seed0Native.Slab11_02
