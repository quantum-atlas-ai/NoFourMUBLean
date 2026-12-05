import KernelAtlas.X.SC175.UpperPairs.Stage
import KernelAtlas.X.SC175.ColorRelaxation.Rows.All
import KernelAtlas.X.SC175.ColorRelaxation.NoTwoStage
import SC175Consumer.AllAtBars
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

/-- The original admissible SC175 set has the full phase cover and physical graph obstruction. -/
noncomputable def stage_at_bars :
    StageCCert ((1 / (2 * Real.pi)) • Pmat tab.pq) (Tmat tcfg2 tq2)
      tq2.rHbar tq2.nbar pq.rbar pq.rFbar := by
  have ht : T2ParOK cfg pq t2cfg tq2 := by decide +kernel
  have hs : labsSmall labs2 = true := by decide +kernel
  have hK : 0 ≤ (pq.Kbar : ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
  exact UpperPairs.stage_from_ordered CoverReplay.all_at_bars parOK ht tabOK labs2OK hs edges_checked
    noTwoRelax hK SourceOperator.source_op le_rfl le_rfl le_rfl le_rfl le_rfl

#print axioms stage_at_bars
run_cmd do
  for ax in ← Lean.collectAxioms ``stage_at_bars do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
