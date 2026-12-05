import KernelAtlas.StageCFromChecks
import KernelAtlas.X.SC175.CoverH2
import KernelAtlas.X.SC175.ColorCertificate.Released
import KernelAtlas.X.SC175.PilotSlabBars
import KernelAtlas.X.SC175.PhysicalRows.All
import Lean.Util.CollectAxioms

/-! The original continuous SC175 certificate with the row-wise physical edge replay. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges

open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

/-- Exclusion throughout the original SC175 admissible set at its published bars. -/
noncomputable def stage_at_bars :
    StageCCert ((1 / (2 * Real.pi)) • Pmat tab.pq) (Tmat tcfg2 tq2)
      tq2.rHbar tq2.nbar pq.rbar pq.rFbar := by
  let ho := Classical.choose edges_checked
  let hasUnbiased := Classical.choose_spec edges_checked
  let hu := Classical.choose hasUnbiased
  have hEdges : edgesOK2 tab cfg pq t2cfg tq2 labs2 oR2 uR2 ho hu = true :=
    Classical.choose_spec hasUnbiased
  have hK : 0 ≤ (pq.Kbar : ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
  have hSmall : labsSmall labs2 = true := by decide +kernel
  exact stageCK2B (coverT2 hK PilotSlabs.source_op le_rfl le_rfl le_rfl le_rfl le_rfl)
    parOK t2parOK tabOK labs2OK hSmall hEdges ColorCertificate.noTwoReleased
    hK PilotSlabs.source_op le_rfl le_rfl le_rfl le_rfl le_rfl

#print axioms stage_at_bars
run_cmd do
  for ax in ← Lean.collectAxioms ``stage_at_bars do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
