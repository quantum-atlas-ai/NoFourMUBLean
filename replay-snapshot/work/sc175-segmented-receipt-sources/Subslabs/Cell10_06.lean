import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell10_06.Part008

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

/-- Every original top-level bin accepts its portion of the source hint stream. -/
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_10 T2_6 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_06

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_10_6 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_10 T2_6 L3 L4 L5 hs_10_6 = true := by
  rw [Replay10_06.original]
  exact Replay10_06.checked
#print axioms sub2_10_6
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_10_6 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
