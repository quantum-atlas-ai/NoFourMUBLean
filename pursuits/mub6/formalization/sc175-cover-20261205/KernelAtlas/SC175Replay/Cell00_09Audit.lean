import KernelAtlas.X.SC175.Subslabs.Cell00_09
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.SC175Replay.Cell00_09Audit
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

/-- Independent audit of the original `Cell00_09` physical-tree declaration. -/
theorem audited_sub2_0_9 :
    subL cfg t2cfg (leafLH labs2 labT2 408) T1_0 T2_9 L3 L4 L5 hs_0_9 = true :=
  sub2_0_9

#print axioms sub2_0_9
#print axioms audited_sub2_0_9

run_cmd do
  let originalAxioms ← Lean.collectAxioms ``sub2_0_9
  let auditedAxioms ← Lean.collectAxioms ``audited_sub2_0_9
  for (name, axioms) in [("sub2_0_9", originalAxioms),
      ("audited_sub2_0_9", auditedAxioms)] do
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {name}: {ax}"

end NoFourMUBs.KernelAtlas.SC175Replay.Cell00_09Audit
