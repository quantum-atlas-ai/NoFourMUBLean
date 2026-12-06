import KernelAtlas.X.SC175.Subslabs.Cell06_09
import KernelAtlas.X.SC175.Subslabs.Cell11_02
import Lean.Elab.Command
import Lean.Util.CollectAxioms

set_option autoImplicit false
namespace NoFourMUBs.KernelAtlas.SC175Replay.TailRootsAudit
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem audited_6_9 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_6 T2_9 L3 L4 L5 hs_6_9 = true := sub2_6_9

theorem audited_11_2 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_11 T2_2 L3 L4 L5 hs_11_2 = true := sub2_11_2

run_cmd do
  for decl in [``NoFourMUBs.KernelAtlas.X.SC175.sub2_6_9, ``NoFourMUBs.KernelAtlas.X.SC175.sub2_11_2, ``audited_6_9, ``audited_11_2] do
    let axs ← Lean.collectAxioms decl
    Lean.logInfo m!"{decl}: {axs}"
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.SC175Replay.TailRootsAudit
