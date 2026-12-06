import Seed1Geometry.InputBridge
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace NoFourMUBs.KernelAtlas.Seed1Geometry
open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

theorem cover_from_windows
    (hsubs : ∀ c1 ∈ NoFourMUBs.KernelAtlas.Seed1Check.L1, ∀ c2 ∈ NoFourMUBs.KernelAtlas.Seed1Check.L2, ∃ hs,
      subL NoFourMUBs.KernelAtlas.Seed1Check.cfg NoFourMUBs.KernelAtlas.Seed1Precision96.t2cfg
        (leafLH NoFourMUBs.KernelAtlas.Seed1Precision96.labs2 NoFourMUBs.KernelAtlas.Seed1Precision96.labT2 783) c1 c2 NoFourMUBs.KernelAtlas.Seed1Check.L3 NoFourMUBs.KernelAtlas.Seed1Check.L4 NoFourMUBs.KernelAtlas.Seed1Check.L5 hs = true)
    (parameters : ParOK NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.pq) (tangent : T2ParOK NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.pq NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.t2cfg NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tq2)
    (table : tabB NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.pq NoFourMUBs.KernelAtlas.Seed1Check.L1 NoFourMUBs.KernelAtlas.Seed1Check.L2 NoFourMUBs.KernelAtlas.Seed1Check.L3 NoFourMUBs.KernelAtlas.Seed1Check.L4 NoFourMUBs.KernelAtlas.Seed1Check.L5 = true)
    (roots : RootsK NoFourMUBs.KernelAtlas.Seed1Check.L1 ∧ RootsK NoFourMUBs.KernelAtlas.Seed1Check.L2 ∧ RootsK NoFourMUBs.KernelAtlas.Seed1Check.L3 ∧ RootsK NoFourMUBs.KernelAtlas.Seed1Check.L4 ∧ RootsK NoFourMUBs.KernelAtlas.Seed1Check.L5)
    (labels : ∀ b < 783, NoFourMUBs.KernelAtlas.Seed1Precision96.labT2 b ∈ NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.labs2)
    {rH n r rF K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ z, cnorm (Qop ((1 / (2 * Real.pi)) • Pmat NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab.pq) z) ≤ K * cnorm z)
    (hKb : K ≤ NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.pq.Kbar) (hr : r ≤ NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.pq.rbar) (hrF : rF ≤ NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.pq.rFbar)
    (hrH : rH ≤ NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tq2.rHbar) (hn : n ≤ NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tq2.nbar) :
    ∀ β : I6 → ℝ, β j0 = 0 → (∀ j, 0 ≤ β j ∧ β j ≤ 1) →
      Covered (Pmat NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab.pq) (Tmat NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.t2cfg.tc NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tq2) rH n r rF NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.W0 (leafL NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.labs2) β := by
  obtain ⟨hW, h1, h2, h3, h4, h5⟩ := tabB_spec table
  obtain ⟨r1, r2, r3, r4, r5⟩ := roots
  have subs : ∀ c1 ∈ NoFourMUBs.KernelAtlas.Seed1Check.L1, ∀ c2 ∈ NoFourMUBs.KernelAtlas.Seed1Check.L2, ∃ hs,
      subL NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.t2cfg (leafLH NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.labs2 NoFourMUBs.KernelAtlas.Seed1Precision96.labT2 783) c1 c2 NoFourMUBs.KernelAtlas.Seed1Check.L3 NoFourMUBs.KernelAtlas.Seed1Check.L4 NoFourMUBs.KernelAtlas.Seed1Check.L5 hs = true := by
    rw [cfg_eq, t2cfg_eq, labels_eq]
    exact hsubs
  exact topL_sound parameters tangent hW hK0 hK hKb hr hrF hrH hn
    (leafLH NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.labs2 NoFourMUBs.KernelAtlas.Seed1Precision96.labT2 783) (leafL NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.labs2) (leafLH_imp NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.labs2 NoFourMUBs.KernelAtlas.Seed1Precision96.labT2 783 labels)
    h1 h2 h3 h4 h5 r1 r2 r3 r4 r5 subs

#print axioms cover_from_windows
run_cmd do
  for ax in ← Lean.collectAxioms ``cover_from_windows do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.Seed1Geometry
