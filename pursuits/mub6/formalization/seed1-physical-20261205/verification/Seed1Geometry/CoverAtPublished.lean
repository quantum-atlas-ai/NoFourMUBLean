import Seed1Geometry.TableOperatorRadii
import Seed1Geometry.CoverFromWindows
import Seed1Geometry.LabelMembership
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.Seed1Geometry
open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

/-- At the original published physical radius, only the finite window
checks remain as an explicit premise. All geometry and labels are bound. -/
theorem cover_at_published
    (hsubs : ∀ c1 ∈ NoFourMUBs.KernelAtlas.Seed1Check.L1, ∀ c2 ∈ NoFourMUBs.KernelAtlas.Seed1Check.L2, ∃ hs,
      subL NoFourMUBs.KernelAtlas.Seed1Check.cfg NoFourMUBs.KernelAtlas.Seed1Precision96.t2cfg (leafLH NoFourMUBs.KernelAtlas.Seed1Precision96.labs2 NoFourMUBs.KernelAtlas.Seed1Precision96.labT2 783)
        c1 c2 NoFourMUBs.KernelAtlas.Seed1Check.L3 NoFourMUBs.KernelAtlas.Seed1Check.L4 NoFourMUBs.KernelAtlas.Seed1Check.L5 hs = true) :
    ∀ β : I6 → ℝ, β j0 = 0 → (∀ j, 0 ≤ β j ∧ β j ≤ 1) →
      Covered (Pmat NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab.pq) (Tmat NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.t2cfg.tc NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tq2)
        ((rPublished : ℝ)/(2*Real.pi)) ((nPublished : ℝ)/(2*Real.pi))
        ((colPublished : ℝ)/(2*Real.pi)) ((fullPublished : ℝ)/(2*Real.pi))
        NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.W0 (leafL NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.labs2) β := by
  have labels : ∀ b < 783, NoFourMUBs.KernelAtlas.Seed1Precision96.labT2 b ∈ NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.labs2 := by
    rw [labels_eq]
    exact all_labels
  have k0 : 0 ≤ (NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.pq.Kbar : ℝ) :=
    Rat.cast_nonneg.mpr (by decide +kernel)
  exact cover_from_windows hsubs ordinary_parameters tangent_parameters table_ok roots_ok labels
    k0 source_op le_rfl bounds.2.2.1 bounds.2.2.2 bounds.1 bounds.2.1

#print axioms cover_at_published
run_cmd do
  for ax in ← Lean.collectAxioms ``cover_at_published do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.Seed1Geometry
