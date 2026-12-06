import KernelAtlas.X.SC175.Subslabs.Cell04_03
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.SC175Replay.Cell04_03Audit
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

/-- Independent audit of the original `Cell04_03` physical-tree declaration. -/
theorem audited_sub2_4_3 :
    subL cfg t2cfg (leafLH labs2 labT2 408) T1_4 T2_3 L3 L4 L5 hs_4_3 = true :=
  sub2_4_3

#print axioms sub2_4_3
#print axioms audited_sub2_4_3

run_cmd do
  let originalAxioms ← Lean.collectAxioms ``sub2_4_3
  let auditedAxioms ← Lean.collectAxioms ``audited_sub2_4_3
  for (name, axioms) in [("sub2_4_3", originalAxioms),
      ("audited_sub2_4_3", auditedAxioms)] do
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {name}: {ax}"

end NoFourMUBs.KernelAtlas.SC175Replay.Cell04_03Audit
