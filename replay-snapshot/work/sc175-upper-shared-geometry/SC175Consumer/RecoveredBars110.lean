import SC175Consumer.RecoveredBars109
import SC175Consumer.AuditedBars0700
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.AuditCover.Extended110
open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas
open ReplayWindows (Window)

/-- Append the newly audited original (7,0) root to the earlier checked windows. -/
noncomputable def recovered : List Window := Extended109.recovered ++ At0700.recovered

/-- The enlarged cohort has 110 of the original published windows. -/
theorem count : recovered.length = 110 := rfl

/-- The new last window is the original (7,0) root. -/
theorem last_coordinates :
    let x := recovered.get ⟨109, by rw [count]; decide⟩
    (x.first.val, x.second.val) = (7,0) := rfl

/-- The continuous exclusion for all 110 audited windows uses the original radii. -/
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

end NoFourMUBs.KernelAtlas.X.SC175.AuditCover.Extended110
