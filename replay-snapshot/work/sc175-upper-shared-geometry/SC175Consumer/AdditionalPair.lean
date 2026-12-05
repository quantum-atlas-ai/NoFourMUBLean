import SC175Consumer.WindowAtPublished
import KernelAtlas.SC175Replay.AdditionalPair
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace NoFourMUBs.KernelAtlas.X.SC175.ReplayWindows.AdditionalPair
open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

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

end NoFourMUBs.KernelAtlas.X.SC175.ReplayWindows.AdditionalPair
