import KernelAtlas.SC175Replay.Window
import KernelAtlas.X.SC175.Subslabs.Cell07_06
import KernelAtlas.X.SC175.Subslabs.Cell09_04
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ReplayWindows.AdditionalPair
open NoFourMUBs.KernelAtlas

/-- The audited root pairs (7,6) and (9,4), using their original hint streams. -/
noncomputable def windows : List Window :=
  [⟨⟨7, by change 7 < 12; decide⟩, ⟨6, by change 6 < 12; decide⟩, ⟨hs_7_6, sub2_7_6⟩⟩,
   ⟨⟨9, by change 9 < 12; decide⟩, ⟨4, by change 4 < 12; decide⟩, ⟨hs_9_4, sub2_9_4⟩⟩]

/-- Both indices in each row refer to the originally published roots. -/
theorem coordinates : windows.map (fun w => (w.first.val,w.second.val)) = [(7,6),(9,4)] := rfl

/-- Each row supplies a kernel-checked integer hint stream. -/
theorem checked (i : Fin windows.length) :
    ∃ hs, subL cfg t2cfg (leafLH labs2 labT2 408)
      (L1.get (windows.get i).first) (L2.get (windows.get i).second) L3 L4 L5 hs = true :=
  (windows.get i).checked

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.ReplayWindows.AdditionalPair
