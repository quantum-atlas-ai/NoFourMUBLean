import KernelAtlas.SC175Replay.Window
import KernelAtlas.X.SC175.Subslabs.Cell01_09
import KernelAtlas.X.SC175.Subslabs.Cell04_02
import KernelAtlas.X.SC175.Subslabs.Cell07_09
import KernelAtlas.X.SC175.Subslabs.Cell10_02
import KernelAtlas.X.SC175.Subslabs.Cell11_05
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.ReplayWindows.NextFive
open NoFourMUBs.KernelAtlas

/-- The independently audited windows in released lexicographic root order. -/
noncomputable def windows : List Window :=
  [⟨⟨1, by change 1 < 12; decide⟩, ⟨9, by change 9 < 12; decide⟩, ⟨hs_1_9, sub2_1_9⟩⟩,
   ⟨⟨4, by change 4 < 12; decide⟩, ⟨2, by change 2 < 12; decide⟩, ⟨hs_4_2, sub2_4_2⟩⟩,
   ⟨⟨7, by change 7 < 12; decide⟩, ⟨9, by change 9 < 12; decide⟩, ⟨hs_7_9, sub2_7_9⟩⟩,
   ⟨⟨10, by change 10 < 12; decide⟩, ⟨2, by change 2 < 12; decide⟩, ⟨hs_10_2, sub2_10_2⟩⟩,
   ⟨⟨11, by change 11 < 12; decide⟩, ⟨5, by change 5 < 12; decide⟩, ⟨hs_11_5, sub2_11_5⟩⟩]

/-- Number of distinct published windows in this cohort. -/
theorem count : windows.length = 5 := rfl

/-- The indices of these kernel checks agree with the raw published root coordinates. -/
theorem coordinates : windows.map (fun w => (w.first.val, w.second.val)) =
    [(1,9), (4,2), (7,9), (10,2), (11,5)] := rfl

/-- Every entry has a full physical tree certificate at the indicated two roots. -/
theorem checked (i : Fin windows.length) :
    ∃ hs, subL cfg t2cfg (leafLH labs2 labT2 408)
      (L1.get (windows.get i).first) (L2.get (windows.get i).second) L3 L4 L5 hs = true :=
  (windows.get i).checked

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.ReplayWindows.NextFive
