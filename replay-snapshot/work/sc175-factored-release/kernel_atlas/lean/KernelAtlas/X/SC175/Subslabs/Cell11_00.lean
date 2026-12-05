import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell11_00.Part013

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

/-- Every original top-level bin accepts its portion of the source hint stream. -/
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_11 T2_0 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_00

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_11_0 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_11 T2_0 L3 L4 L5 hs_11_0 = true := by
  rw [Replay11_00.original]
  exact Replay11_00.checked
#print axioms sub2_11_0
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_11_0 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
