import KernelAtlas.SC175Replay.AllRootChecksExceptFive
import KernelAtlas.X.SC175.Subslabs.Cell00_09
import KernelAtlas.X.SC175.Subslabs.Cell00_11
import KernelAtlas.X.SC175.Subslabs.Cell05_02
import KernelAtlas.X.SC175.Subslabs.Cell07_08
import KernelAtlas.X.SC175.Subslabs.Cell10_03
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ReplayRoots
open NoFourMUBs.KernelAtlas

/-- All 144 released root checks; the 139-root joint audit and the five
historically missing roots are combined without re-reducing their hints. -/
theorem all_roots : ∀ c1 ∈ L1, ∀ c2 ∈ L2, ∃ hs,
    subL cfg t2cfg (leafLH labs2 labT2 408) c1 c2 L3 L4 L5 hs = true :=
  Partial139.all_roots_of_remaining ⟨_,sub2_0_9⟩ ⟨_,sub2_0_11⟩
    ⟨_,sub2_5_2⟩ ⟨_,sub2_7_8⟩ ⟨_,sub2_10_3⟩

#print axioms all_roots
run_cmd do
  for ax in ← Lean.collectAxioms ``all_roots do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175.ReplayRoots
