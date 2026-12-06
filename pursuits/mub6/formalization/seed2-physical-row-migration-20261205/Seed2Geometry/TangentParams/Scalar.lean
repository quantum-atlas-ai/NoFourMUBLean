import KernelAtlas.Seed2Check.PhysicalPairs.Input
import KernelAtlas.Tangent2S
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.Seed2Geometry
open Hadamard6 NoFourMUBs.KernelAtlas
theorem scalar_bounds :
    NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.pq.E * (12 + NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.pq.E) * NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.Z ^ 2 ≤ (NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.t2cfg.ke : ℚ) ∧
    NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.pq.E * NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg.Z ≤ (NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.t2cfg.eZ : ℚ) ∧ 0 < NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tq2.DT ∧ 0 ≤ NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tq2.rHbar ∧ 0 ≤ NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.tq2.nbar := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change ((36873 : ℚ) / 549755813888) * (12 + ((36873 : ℚ) / 549755813888)) * (268435456 : ℚ) ^ 2 ≤ (57996214597 : ℚ)
    norm_num
  · change ((36873 : ℚ) / 549755813888) * (268435456 : ℚ) ≤ (19 : ℚ)
    norm_num
  · change 0 < (1152921504606846976 : Nat)
    norm_num
  · change 0 ≤ ((17499271073 : ℚ) / 1099511627776)
    norm_num
  · change 0 ≤ ((1649334529 : ℚ) / 1099511627776)
    norm_num


#print axioms scalar_bounds
run_cmd do
  for decl in [``scalar_bounds] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.Seed2Geometry
