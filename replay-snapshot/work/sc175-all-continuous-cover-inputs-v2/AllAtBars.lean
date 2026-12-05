import KernelAtlas.SC175Replay.AllRootChecks
import SC175Consumer.CoverReplay
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace NoFourMUBs.KernelAtlas.X.SC175.CoverReplay
open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

/-- Every phase of the original SC175 admissible set is covered at the published bounds. -/
theorem all_at_bars :
    ∀ β : I6 → ℝ, β j0 = 0 → (∀ j, 0 ≤ β j ∧ β j ≤ 1) →
      Covered (Pmat tab.pq) (Tmat tcfg2 tq2) tq2.rHbar tq2.nbar pq.rbar pq.rFbar cfg.W0 (leafL labs2) β :=
  covered_at_bars ReplayRoots.all_roots

#print axioms all_at_bars
run_cmd do
  for ax in ← Lean.collectAxioms ``all_at_bars do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.CoverReplay
