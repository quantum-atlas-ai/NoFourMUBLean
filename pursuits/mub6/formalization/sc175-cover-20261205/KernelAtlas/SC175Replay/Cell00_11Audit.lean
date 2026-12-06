import KernelAtlas.X.SC175.Subslabs.Cell00_11
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.SC175Replay.Cell00_11Audit
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

/-- Independent audit of the original `Cell00_11` physical-tree declaration. -/
theorem audited_sub2_0_11 :
    subL cfg t2cfg (leafLH labs2 labT2 408) T1_0 T2_11 L3 L4 L5 hs_0_11 = true :=
  sub2_0_11

#print axioms sub2_0_11
#print axioms audited_sub2_0_11

run_cmd do
  let originalAxioms ← Lean.collectAxioms ``sub2_0_11
  let auditedAxioms ← Lean.collectAxioms ``audited_sub2_0_11
  for (name, axioms) in [("sub2_0_11", originalAxioms),
      ("audited_sub2_0_11", auditedAxioms)] do
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {name}: {ax}"

end NoFourMUBs.KernelAtlas.SC175Replay.Cell00_11Audit
