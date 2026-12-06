import KernelAtlas.X.SC175.Subslabs.Cell05_02
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.SC175Replay.Cell05_02Audit
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

/-- Independent audit of the original `Cell05_02` physical-tree declaration. -/
theorem audited_sub2_5_2 :
    subL cfg t2cfg (leafLH labs2 labT2 408) T1_5 T2_2 L3 L4 L5 hs_5_2 = true :=
  sub2_5_2

#print axioms sub2_5_2
#print axioms audited_sub2_5_2

run_cmd do
  let originalAxioms ← Lean.collectAxioms ``sub2_5_2
  let auditedAxioms ← Lean.collectAxioms ``audited_sub2_5_2
  for (name, axioms) in [("sub2_5_2", originalAxioms),
      ("audited_sub2_5_2", auditedAxioms)] do
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {name}: {ax}"

end NoFourMUBs.KernelAtlas.SC175Replay.Cell05_02Audit
