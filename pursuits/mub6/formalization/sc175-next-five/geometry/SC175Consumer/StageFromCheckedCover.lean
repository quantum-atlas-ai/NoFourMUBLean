import KernelAtlas.SC175Replay.LabelSizes
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.UpperPairs.Stage
import KernelAtlas.X.SC175.UpperPairs.Rows.All
import KernelAtlas.X.SC175.ColorCertificate.Released
import SC175Consumer.PublishedOperator
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

private theorem small_labels : labsSmall labs2 = true := ReplayLabelSizes.small

/-- Combine an exact cover at the published radii and tangent parameters with
the checked original physical edges and the original coloring. -/
noncomputable def stage_from_cover (parameters : T2ParOK cfg pq t2cfg tq2)
    (cover : ∀ β : I6 → ℝ, β j0 = 0 → (∀ j, 0 ≤ β j ∧ β j ≤ 1) →
      Covered (Pmat tab.pq) (Tmat tcfg2 tq2) tq2.rHbar tq2.nbar pq.rbar pq.rFbar cfg.W0 (leafL labs2) β) :
    StageCCert ((1 / (2 * Real.pi)) • Pmat tab.pq) (Tmat tcfg2 tq2)
      tq2.rHbar tq2.nbar pq.rbar pq.rFbar := by
  have nonnegative : 0 ≤ (pq.Kbar : ℝ) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, bound, _⟩ := parOK
    exact Rat.cast_nonneg.mpr bound
  exact stage_from_ordered
    (tb := tab) (c := cfg) (pq := pq) (t := t2cfg) (tq := tq2)
    (L1 := L1) (L2 := L2) (L3 := L3) (L4 := L4) (L5 := L5)
    (rH := tq2.rHbar) (n := tq2.nbar) (r := pq.rbar) (rF := pq.rFbar)
    (labs := labs2) (oR := oR2) (uR := uR2) (K := pq.Kbar)
    cover parOK parameters tabOK labs2OK small_labels edges_checked ColorCertificate.noTwoReleased
    nonnegative ReplayWindows.SourceOperator.source_op le_rfl le_rfl le_rfl le_rfl le_rfl

#print axioms stage_from_cover
run_cmd do
  for ax in ← Lean.collectAxioms ``stage_from_cover do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
