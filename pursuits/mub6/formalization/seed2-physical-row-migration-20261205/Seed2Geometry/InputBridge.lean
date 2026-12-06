import MUB6Joint.SeedReplay.Seed0002.Precision96.Labels
import KernelAtlas.Seed2Check.PhysicalPairs.Input
import Lean.Elab.Command
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.Seed2Geometry
open NoFourMUBs.KernelAtlas
-- The replay's tab and pq are not exported by the pure Data module.
-- The continuous consumer instead uses the original PhysicalPairs table.
theorem cfg_eq : Seed2Check.PhysicalPairs.cfg = Seed2Check.cfg := rfl
theorem tcfg_eq : Seed2Check.PhysicalPairs.tcfg2 = Seed2Precision96.tcfg2 := rfl
theorem t2cfg_eq : Seed2Check.PhysicalPairs.t2cfg = Seed2Precision96.t2cfg := rfl
theorem labels_eq : Seed2Check.PhysicalPairs.labs2 = Seed2Precision96.labs2 := rfl

#print axioms cfg_eq
#print axioms tcfg_eq
#print axioms t2cfg_eq
#print axioms labels_eq
run_cmd do
  for decl in [``cfg_eq, ``tcfg_eq, ``t2cfg_eq, ``labels_eq] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.Seed2Geometry
