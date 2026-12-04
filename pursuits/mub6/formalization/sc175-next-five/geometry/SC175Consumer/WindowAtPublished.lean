import SC175Consumer.CoverFromAuditedParams
import KernelAtlas.SC175Replay.Window
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.AuditCover
open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas
open ReplayWindows (Window)

/-- Any checked original pair of roots gives continuous phase coverage on that
pair at the operator and all four radii used by the published exclusion. -/
theorem window_at_bars (w : Window) (β : I6 → ℝ) (h0 : β j0 = 0)
    (h1 : |β m1 - (L1.get w.first).k / 192| ≤ 2^3 / 192)
    (h2 : |β m2 - (L2.get w.second).k / 192| ≤ 2^3 / 192)
    (cube : ∀ j, 0 ≤ β j ∧ β j ≤ 1) :
    Covered (Pmat tab.pq) (Tmat tcfg2 tq2) tq2.rHbar tq2.nbar pq.rbar pq.rFbar cfg.W0 (leafL labs2) β := by
  obtain ⟨hW, hT1, hT2, hT3, hT4, hT5⟩ := tabB_spec tabOK
  obtain ⟨_, _, hR3, hR4, hR5⟩ := rootsOK
  obtain ⟨hs, checked⟩ := w.checked
  have bar0 : 0 ≤ (pq.Kbar : ℝ) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, bound, _⟩ := parOK
    exact Rat.cast_nonneg.mpr bound
  exact subL_sound parOK parameter_check hW bar0 ReplayWindows.SourceOperator.source_op
    le_rfl le_rfl le_rfl le_rfl le_rfl (leafLH labs2 labT2 408) (leafL labs2)
    (leafLH_imp labs2 labT2 408 ReplayLabels.all_labels)
    (hT1 _ (List.get_mem _ _)) (hT2 _ (List.get_mem _ _)) hT3 hT4 hT5 hR3 hR4 hR5 checked β h0 h1 h2 cube

#print axioms window_at_bars
run_cmd do
  for ax in ← Lean.collectAxioms ``window_at_bars do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.AuditCover
