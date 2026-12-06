import Seed1Geometry.AllWindows
import Seed1Geometry.CoverAtPublished
import Lean.Util.CollectAxioms
import Lean.Elab.Command
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.Seed1Geometry
open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas
theorem published_covered :
    ∀ β : I6 → ℝ, β j0 = 0 → (∀ j, 0 ≤ β j ∧ β j ≤ 1) →
      Covered (Pmat NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tab.pq) (Tmat NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.t2cfg.tc NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.tq2)
        ((rPublished : ℝ)/(2*Real.pi)) ((nPublished : ℝ)/(2*Real.pi))
        ((colPublished : ℝ)/(2*Real.pi)) ((fullPublished : ℝ)/(2*Real.pi))
        NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.cfg.W0 (leafL NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.labs2) β :=
  cover_at_published all_windows

#print axioms published_covered
run_cmd do
  for ax in ← Lean.collectAxioms ``published_covered do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.Seed1Geometry
