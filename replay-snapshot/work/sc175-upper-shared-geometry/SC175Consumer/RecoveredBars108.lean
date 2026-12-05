import SC175Consumer.RecoveredBars107
import SC175Consumer.AuditedBars0908
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.AuditCover.Extended108
open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas
open ReplayWindows (Window)

/-- Append the newly audited original (9,8) root to the earlier checked windows. -/
noncomputable def recovered : List Window := Extended107.recovered ++ At0908.recovered

/-- The enlarged cohort has 108 of the original published windows. -/
theorem count : recovered.length = 108 := rfl

/-- The new last window is the original (9,8) root. -/
theorem last_coordinates :
    let x := recovered.get ⟨107, by rw [count]; decide⟩
    (x.first.val, x.second.val) = (9,8) := rfl

/-- The continuous exclusion for all 108 audited windows uses the original radii. -/
theorem recovered_at_bars (i : Fin recovered.length) (β : I6 → ℝ) (h0 : β j0 = 0)
    (h1 : |β m1 - (L1.get (recovered.get i).first).k / 192| ≤ 2^3 / 192)
    (h2 : |β m2 - (L2.get (recovered.get i).second).k / 192| ≤ 2^3 / 192)
    (cube : ∀ j, 0 ≤ β j ∧ β j ≤ 1) :
    Covered (Pmat tab.pq) (Tmat tcfg2 tq2) tq2.rHbar tq2.nbar pq.rbar pq.rFbar cfg.W0 (leafL labs2) β :=
  AuditCover.window_at_bars (recovered.get i) β h0 h1 h2 cube

#print axioms recovered_at_bars
run_cmd do
  for decl in #[``count, ``last_coordinates, ``recovered_at_bars] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.AuditCover.Extended108
