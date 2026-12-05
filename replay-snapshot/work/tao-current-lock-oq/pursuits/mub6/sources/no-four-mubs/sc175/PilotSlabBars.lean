import KernelAtlas.X.SC175.PilotSlabs
import KernelAtlas.X.SC175.SigmaOperator
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace NoFourMUBs.KernelAtlas.X.SC175.PilotSlabs
open Hadamard6 NoFourMUBs NoFourMUBs.StageC NoFourMUBs.KernelAtlas

/-- The published Fourier center satisfies the operator bound with its original rational upper bound. -/
theorem source_op (z : I6 → ℂ) :
    cnorm (Qop ((1 / (2 * Real.pi)) • Pmat tab.pq) z) ≤ (pq.Kbar:ℝ) * cnorm z := by
  have eq : tabN.pq = tab.pq := by funext i j; rfl
  rw [← eq]
  exact opnorm_sound e0OK_ (by decide +kernel : 1 + e0q/4 ≤ pq.Kbar^2)
    (by decide +kernel : 0 ≤ pq.Kbar) z

/-- Every real phase in the four physical slabs is covered at the four original Stage C upper bounds. -/
theorem covered_at_bars (i : Fin 4) (β : I6 → ℝ) (h0 : β j0 = 0)
    (h1 : |β m1-T1_0.k/192| ≤ 2^3/192) (h2 : |β m2-(second i).k/192| ≤ 2^3/192)
    (hβ : ∀ j, 0 ≤ β j ∧ β j ≤ 1) :
    Covered (Pmat tab.pq) (Tmat tcfg2 tq2) tq2.rHbar tq2.nbar pq.rbar pq.rFbar cfg.W0 (leafL labs2) β :=
  covered i (Rat.cast_nonneg.mpr (by decide +kernel)) source_op le_rfl le_rfl le_rfl le_rfl le_rfl β h0 h1 h2 hβ

#print axioms covered_at_bars
run_cmd do
  for ax in ← Lean.collectAxioms ``covered_at_bars do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175.PilotSlabs
