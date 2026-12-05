import SC175Consumer.WindowAtPublished
import KernelAtlas.X.SC175.Subslabs.Cell09_04
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace NoFourMUBs.KernelAtlas.X.SC175.AuditCover.Pinned0904
open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas
open ReplayWindows (Window)

/-- The original root pair and the kernel-checked published hint stream. -/
noncomputable def window : Window where
  first := ⟨9, by change 9 < 12; decide⟩
  second := ⟨4, by change 4 < 12; decide⟩
  checked := by
    exact ⟨hs_9_4, sub2_9_4⟩

/-- This pair supplies continuous coverage at all four original SC175 radii. -/
theorem at_bars (β : I6 → ℝ) (h0 : β j0 = 0)
    (h1 : |β m1 - T1_9.k / 192| ≤ 2^3 / 192)
    (h2 : |β m2 - T2_4.k / 192| ≤ 2^3 / 192)
    (cube : ∀ j, 0 ≤ β j ∧ β j ≤ 1) :
    Covered (Pmat tab.pq) (Tmat tcfg2 tq2) tq2.rHbar tq2.nbar pq.rbar pq.rFbar cfg.W0 (leafL labs2) β :=
  window_at_bars window β h0 h1 h2 cube

#print axioms at_bars
run_cmd do
  for ax in ← Lean.collectAxioms ``at_bars do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.AuditCover.Pinned0904
