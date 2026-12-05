import MUB6Joint.SecondArithmetic.Precision96.Window0000.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

namespace NoFourMUBs.KernelAtlas.Seed1Precision96.Window0000
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed1Check

theorem block00 : runRoot T3_0 suffix00 = some suffix01 := by
  first
  | exact (show ∀ tail : List Nat, runRoot T3_0 (hints00 ++ tail) = some tail from by
      intro tail
      rfl) suffix01
  | decide +kernel

end NoFourMUBs.KernelAtlas.Seed1Precision96.Window0000
