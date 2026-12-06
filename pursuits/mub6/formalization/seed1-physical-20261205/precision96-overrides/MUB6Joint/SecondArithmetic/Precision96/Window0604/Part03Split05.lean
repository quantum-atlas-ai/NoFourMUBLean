import MUB6Joint.SecondArithmetic.Precision96.Window0604.Part03SplitData

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

namespace NoFourMUBs.KernelAtlas.Seed1Precision96.Window0604
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed1Check

theorem splitBlock05 : runFour T4_5 splitSuffix05 = some splitSuffix06 := by
  first
  | exact (show ∀ tail : List Nat, runFour T4_5 (piece05 ++ tail) = some tail from by
      intro tail
      rfl) splitSuffix06
  | decide +kernel

end NoFourMUBs.KernelAtlas.Seed1Precision96.Window0604
