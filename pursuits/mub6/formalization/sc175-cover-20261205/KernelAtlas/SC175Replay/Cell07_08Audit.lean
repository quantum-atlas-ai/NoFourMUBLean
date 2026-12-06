import KernelAtlas.X.SC175.Subslabs.Cell07_08
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.SC175Replay.Cell07_08Audit
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

/-- Independent audit of the original `Cell07_08` physical-tree declaration. -/
theorem audited_sub2_7_8 :
    subL cfg t2cfg (leafLH labs2 labT2 408) T1_7 T2_8 L3 L4 L5 hs_7_8 = true :=
  sub2_7_8

#print axioms sub2_7_8
#print axioms audited_sub2_7_8

run_cmd do
  let originalAxioms ← Lean.collectAxioms ``sub2_7_8
  let auditedAxioms ← Lean.collectAxioms ``audited_sub2_7_8
  for (name, axioms) in [("sub2_7_8", originalAxioms),
      ("audited_sub2_7_8", auditedAxioms)] do
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {name}: {ax}"

end NoFourMUBs.KernelAtlas.SC175Replay.Cell07_08Audit
