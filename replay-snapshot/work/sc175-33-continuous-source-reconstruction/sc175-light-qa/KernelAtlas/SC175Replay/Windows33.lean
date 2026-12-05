import KernelAtlas.SC175Replay.Window
import KernelAtlas.X.SC175.Subslabs.Cell00_00
import KernelAtlas.X.SC175.Subslabs.Cell00_01
import KernelAtlas.X.SC175.Subslabs.Cell00_02
import KernelAtlas.X.SC175.Subslabs.Cell00_03
import KernelAtlas.X.SC175.Subslabs.Cell00_04
import KernelAtlas.X.SC175.Subslabs.Cell00_08
import KernelAtlas.X.SC175.Subslabs.Cell01_01
import KernelAtlas.X.SC175.Subslabs.Cell01_02
import KernelAtlas.X.SC175.Subslabs.Cell01_07
import KernelAtlas.X.SC175.Subslabs.Cell02_05
import KernelAtlas.X.SC175.Subslabs.Cell02_06
import KernelAtlas.X.SC175.Subslabs.Cell03_05
import KernelAtlas.X.SC175.Subslabs.Cell03_06
import KernelAtlas.X.SC175.Subslabs.Cell04_04
import KernelAtlas.X.SC175.Subslabs.Cell04_09
import KernelAtlas.X.SC175.Subslabs.Cell04_10
import KernelAtlas.X.SC175.Subslabs.Cell05_03
import KernelAtlas.X.SC175.Subslabs.Cell05_09
import KernelAtlas.X.SC175.Subslabs.Cell05_10
import KernelAtlas.X.SC175.Subslabs.Cell06_01
import KernelAtlas.X.SC175.Subslabs.Cell06_02
import KernelAtlas.X.SC175.Subslabs.Cell06_08
import KernelAtlas.X.SC175.Subslabs.Cell07_01
import KernelAtlas.X.SC175.Subslabs.Cell07_02
import KernelAtlas.X.SC175.Subslabs.Cell08_05
import KernelAtlas.X.SC175.Subslabs.Cell08_06
import KernelAtlas.X.SC175.Subslabs.Cell09_05
import KernelAtlas.X.SC175.Subslabs.Cell09_06
import KernelAtlas.X.SC175.Subslabs.Cell10_09
import KernelAtlas.X.SC175.Subslabs.Cell10_10
import KernelAtlas.X.SC175.Subslabs.Cell11_03
import KernelAtlas.X.SC175.Subslabs.Cell11_09
import KernelAtlas.X.SC175.Subslabs.Cell11_10
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.ReplayWindows.Windows33
open NoFourMUBs.KernelAtlas

/-- The independently audited windows in released lexicographic root order. -/
noncomputable def windows : List Window :=
  [⟨⟨0, by change 0 < 12; decide⟩, ⟨0, by change 0 < 12; decide⟩, ⟨hs_0_0, sub2_0_0⟩⟩,
   ⟨⟨0, by change 0 < 12; decide⟩, ⟨1, by change 1 < 12; decide⟩, ⟨hs_0_1, sub2_0_1⟩⟩,
   ⟨⟨0, by change 0 < 12; decide⟩, ⟨2, by change 2 < 12; decide⟩, ⟨hs_0_2, sub2_0_2⟩⟩,
   ⟨⟨0, by change 0 < 12; decide⟩, ⟨3, by change 3 < 12; decide⟩, ⟨hs_0_3, sub2_0_3⟩⟩,
   ⟨⟨0, by change 0 < 12; decide⟩, ⟨4, by change 4 < 12; decide⟩, ⟨hs_0_4, sub2_0_4⟩⟩,
   ⟨⟨0, by change 0 < 12; decide⟩, ⟨8, by change 8 < 12; decide⟩, ⟨hs_0_8, sub2_0_8⟩⟩,
   ⟨⟨1, by change 1 < 12; decide⟩, ⟨1, by change 1 < 12; decide⟩, ⟨hs_1_1, sub2_1_1⟩⟩,
   ⟨⟨1, by change 1 < 12; decide⟩, ⟨2, by change 2 < 12; decide⟩, ⟨hs_1_2, sub2_1_2⟩⟩,
   ⟨⟨1, by change 1 < 12; decide⟩, ⟨7, by change 7 < 12; decide⟩, ⟨hs_1_7, sub2_1_7⟩⟩,
   ⟨⟨2, by change 2 < 12; decide⟩, ⟨5, by change 5 < 12; decide⟩, ⟨hs_2_5, sub2_2_5⟩⟩,
   ⟨⟨2, by change 2 < 12; decide⟩, ⟨6, by change 6 < 12; decide⟩, ⟨hs_2_6, sub2_2_6⟩⟩,
   ⟨⟨3, by change 3 < 12; decide⟩, ⟨5, by change 5 < 12; decide⟩, ⟨hs_3_5, sub2_3_5⟩⟩,
   ⟨⟨3, by change 3 < 12; decide⟩, ⟨6, by change 6 < 12; decide⟩, ⟨hs_3_6, sub2_3_6⟩⟩,
   ⟨⟨4, by change 4 < 12; decide⟩, ⟨4, by change 4 < 12; decide⟩, ⟨hs_4_4, sub2_4_4⟩⟩,
   ⟨⟨4, by change 4 < 12; decide⟩, ⟨9, by change 9 < 12; decide⟩, ⟨hs_4_9, sub2_4_9⟩⟩,
   ⟨⟨4, by change 4 < 12; decide⟩, ⟨10, by change 10 < 12; decide⟩, ⟨hs_4_10, sub2_4_10⟩⟩,
   ⟨⟨5, by change 5 < 12; decide⟩, ⟨3, by change 3 < 12; decide⟩, ⟨hs_5_3, sub2_5_3⟩⟩,
   ⟨⟨5, by change 5 < 12; decide⟩, ⟨9, by change 9 < 12; decide⟩, ⟨hs_5_9, sub2_5_9⟩⟩,
   ⟨⟨5, by change 5 < 12; decide⟩, ⟨10, by change 10 < 12; decide⟩, ⟨hs_5_10, sub2_5_10⟩⟩,
   ⟨⟨6, by change 6 < 12; decide⟩, ⟨1, by change 1 < 12; decide⟩, ⟨hs_6_1, sub2_6_1⟩⟩,
   ⟨⟨6, by change 6 < 12; decide⟩, ⟨2, by change 2 < 12; decide⟩, ⟨hs_6_2, sub2_6_2⟩⟩,
   ⟨⟨6, by change 6 < 12; decide⟩, ⟨8, by change 8 < 12; decide⟩, ⟨hs_6_8, sub2_6_8⟩⟩,
   ⟨⟨7, by change 7 < 12; decide⟩, ⟨1, by change 1 < 12; decide⟩, ⟨hs_7_1, sub2_7_1⟩⟩,
   ⟨⟨7, by change 7 < 12; decide⟩, ⟨2, by change 2 < 12; decide⟩, ⟨hs_7_2, sub2_7_2⟩⟩,
   ⟨⟨8, by change 8 < 12; decide⟩, ⟨5, by change 5 < 12; decide⟩, ⟨hs_8_5, sub2_8_5⟩⟩,
   ⟨⟨8, by change 8 < 12; decide⟩, ⟨6, by change 6 < 12; decide⟩, ⟨hs_8_6, sub2_8_6⟩⟩,
   ⟨⟨9, by change 9 < 12; decide⟩, ⟨5, by change 5 < 12; decide⟩, ⟨hs_9_5, sub2_9_5⟩⟩,
   ⟨⟨9, by change 9 < 12; decide⟩, ⟨6, by change 6 < 12; decide⟩, ⟨hs_9_6, sub2_9_6⟩⟩,
   ⟨⟨10, by change 10 < 12; decide⟩, ⟨9, by change 9 < 12; decide⟩, ⟨hs_10_9, sub2_10_9⟩⟩,
   ⟨⟨10, by change 10 < 12; decide⟩, ⟨10, by change 10 < 12; decide⟩, ⟨hs_10_10, sub2_10_10⟩⟩,
   ⟨⟨11, by change 11 < 12; decide⟩, ⟨3, by change 3 < 12; decide⟩, ⟨hs_11_3, sub2_11_3⟩⟩,
   ⟨⟨11, by change 11 < 12; decide⟩, ⟨9, by change 9 < 12; decide⟩, ⟨hs_11_9, sub2_11_9⟩⟩,
   ⟨⟨11, by change 11 < 12; decide⟩, ⟨10, by change 10 < 12; decide⟩, ⟨hs_11_10, sub2_11_10⟩⟩]

/-- Number of distinct published windows in this cohort. -/
theorem count : windows.length = 33 := rfl

/-- The indices of these kernel checks agree with the raw published root coordinates. -/
theorem coordinates : windows.map (fun w => (w.first.val, w.second.val)) =
    [(0,0), (0,1), (0,2), (0,3), (0,4), (0,8), (1,1), (1,2), (1,7), (2,5), (2,6), (3,5), (3,6), (4,4), (4,9), (4,10), (5,3), (5,9), (5,10), (6,1), (6,2), (6,8), (7,1), (7,2), (8,5), (8,6), (9,5), (9,6), (10,9), (10,10), (11,3), (11,9), (11,10)] := rfl

/-- Every entry has a full physical tree certificate at the indicated two roots. -/
theorem checked (i : Fin windows.length) :
    ∃ hs, subL cfg t2cfg (leafLH labs2 labT2 408)
      (L1.get (windows.get i).first) (L2.get (windows.get i).second) L3 L4 L5 hs = true :=
  (windows.get i).checked

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.ReplayWindows.Windows33
