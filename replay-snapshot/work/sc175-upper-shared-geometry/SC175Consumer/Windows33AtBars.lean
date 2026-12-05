import SC175Consumer.Windows33
import SC175Consumer.PublishedOperator
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
namespace NoFourMUBs.KernelAtlas.X.SC175.ReplayWindows.Windows33
open Hadamard6 NoFourMUBs NoFourMUBs.StageC NoFourMUBs.KernelAtlas

/-- Each of the 33 certified continuous SC175 windows at the four published radii and the original operator bound. -/
theorem at_bars (i : Fin windows.length) (β : I6 → ℝ) (h0 : β j0 = 0)
    (h1 : |β m1 - (L1.get (windows.get i).first).k / 192| ≤ 2 ^ 3 / 192)
    (h2 : |β m2 - (L2.get (windows.get i).second).k / 192| ≤ 2 ^ 3 / 192)
    (hβ : ∀ j, 0 ≤ β j ∧ β j ≤ 1) :
    Covered (Pmat tab.pq) (Tmat tcfg2 tq2) tq2.rHbar tq2.nbar pq.rbar pq.rFbar cfg.W0 (leafL labs2) β :=
  covered i (Rat.cast_nonneg.mpr (by decide +kernel)) SourceOperator.source_op
    le_rfl le_rfl le_rfl le_rfl le_rfl β h0 h1 h2 hβ

#print axioms at_bars
run_cmd do
  for ax in ← Lean.collectAxioms ``at_bars do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175.ReplayWindows.Windows33
