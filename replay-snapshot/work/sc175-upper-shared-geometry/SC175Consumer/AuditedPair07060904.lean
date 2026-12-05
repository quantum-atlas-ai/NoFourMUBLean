import SC175Consumer.WindowAtPublished
import KernelAtlas.SC175Replay.Window
import KernelAtlas.X.SC175.Subslabs.Cell07_06
import KernelAtlas.X.SC175.Subslabs.Cell09_04
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace NoFourMUBs.KernelAtlas.X.SC175.AuditCover.At07060904
open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas
open ReplayWindows (Window)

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


/-- The checked root pairs supply continuous coverage with the published
operator and the four original radii. -/
theorem covered (i : Fin windows.length) (β : I6 → ℝ) (h0 : β j0 = 0)
    (h1 : |β m1 - (L1.get (windows.get i).first).k / 192| ≤ 2^3 / 192)
    (h2 : |β m2 - (L2.get (windows.get i).second).k / 192| ≤ 2^3 / 192)
    (cube : ∀ j, 0 ≤ β j ∧ β j ≤ 1) :
    Covered (Pmat tab.pq) (Tmat tcfg2 tq2) tq2.rHbar tq2.nbar pq.rbar pq.rFbar cfg.W0 (leafL labs2) β :=
  AuditCover.window_at_bars (windows.get i) β h0 h1 h2 cube

#print axioms covered
run_cmd do
  for ax in ← Lean.collectAxioms ``covered do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.AuditCover.At07060904
