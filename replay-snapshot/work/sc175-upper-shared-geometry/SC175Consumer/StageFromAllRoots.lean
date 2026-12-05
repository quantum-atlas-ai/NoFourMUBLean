import KernelAtlas.SC175Replay.AllRootChecks
import SC175Consumer.CoverFromAuditedParams
import SC175Consumer.StageFromCheckedCover
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

/-- Every phase at the original four radii is covered by the 144 checked root pairs. -/
theorem all_at_original_bars :
    ∀ β : I6 → ℝ, β j0 = 0 → (∀ j, 0 ≤ β j ∧ β j ≤ 1) →
      Covered (Pmat tab.pq) (Tmat tcfg2 tq2) tq2.rHbar tq2.nbar pq.rbar pq.rFbar cfg.W0 (leafL labs2) β :=
  AuditCover.covered_at_bars ReplayRoots.all_roots

/-- The original SC175 tree and physical graph at the published perturbation radii. -/
noncomputable def checked_stage :
    StageCCert ((1 / (2 * Real.pi)) • Pmat tab.pq) (Tmat tcfg2 tq2)
      tq2.rHbar tq2.nbar pq.rbar pq.rFbar :=
  stage_from_cover AuditCover.parameter_check all_at_original_bars

#print axioms all_at_original_bars
#print axioms checked_stage
run_cmd do
  for decl in [``all_at_original_bars, ``checked_stage] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
