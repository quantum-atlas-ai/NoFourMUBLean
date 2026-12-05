import KernelAtlas.X.SC175.Subslabs.Cell00_04
import Lean.Elab.Command
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6PhysicalImport
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

/-- The imported dense checked source slab provides the exact original geometric assembly input. -/
theorem sub04 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_0 T2_4 L3 L4 L5 hs_0_4 = true :=
  sub2_0_4

#print axioms sub04
run_cmd do
  for ax in ← Lean.collectAxioms ``sub04 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6PhysicalImport
