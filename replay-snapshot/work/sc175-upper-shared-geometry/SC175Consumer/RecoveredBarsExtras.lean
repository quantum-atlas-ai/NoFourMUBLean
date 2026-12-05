import SC175Consumer.WindowAtPublished
import KernelAtlas.X.SC175.Subslabs.Cell05_08
import KernelAtlas.X.SC175.Subslabs.Cell06_03

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.AuditCover.Extra
open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas
open ReplayWindows (Window)

/-- Certified root windows in their original index order. -/
noncomputable def recovered : List Window :=
  [⟨⟨5, by change 5 < 12; decide⟩, ⟨8, by change 8 < 12; decide⟩, ⟨hs_5_8, sub2_5_8⟩⟩,
   ⟨⟨6, by change 6 < 12; decide⟩, ⟨3, by change 3 < 12; decide⟩, ⟨hs_6_3, sub2_6_3⟩⟩]

/-- Every checked window is tied to its original pair of root indices. -/
theorem coordinates : recovered.map (fun w => (w.first.val,w.second.val)) = [(5,8), (6,3)] := rfl

/-- Apply the physical cover to the exact published roots and radii. -/
theorem recovered_at_bars (i : Fin recovered.length) (β : I6 → ℝ) (h0 : β j0 = 0)
    (h1 : |β m1 - (L1.get (recovered.get i).first).k / 192| ≤ 2^3 / 192)
    (h2 : |β m2 - (L2.get (recovered.get i).second).k / 192| ≤ 2^3 / 192)
    (cube : ∀ j, 0 ≤ β j ∧ β j ≤ 1) :
    Covered (Pmat tab.pq) (Tmat tcfg2 tq2) tq2.rHbar tq2.nbar pq.rbar pq.rFbar cfg.W0 (leafL labs2) β :=
  window_at_bars (recovered.get i) β h0 h1 h2 cube

#print axioms recovered_at_bars
run_cmd do
  for ax in ← Lean.collectAxioms ``recovered_at_bars do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.AuditCover.Extra
