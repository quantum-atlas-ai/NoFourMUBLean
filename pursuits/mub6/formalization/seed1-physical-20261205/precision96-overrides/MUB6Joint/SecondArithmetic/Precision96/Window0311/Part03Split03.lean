import MUB6Joint.SecondArithmetic.Precision96.Window0311.Part03SplitData

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

namespace NoFourMUBs.KernelAtlas.Seed1Precision96.Window0311
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed1Check

theorem splitBlock03 : runFour T4_3 splitSuffix03 = some splitSuffix04 := by
  first
  | exact (show ∀ tail : List Nat, runFour T4_3 (piece03 ++ tail) = some tail from by
      intro tail
      rfl) splitSuffix04
  | decide +kernel

end NoFourMUBs.KernelAtlas.Seed1Precision96.Window0311
