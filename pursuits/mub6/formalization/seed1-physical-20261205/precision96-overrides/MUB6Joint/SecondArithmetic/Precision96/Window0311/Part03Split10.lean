import MUB6Joint.SecondArithmetic.Precision96.Window0311.Part03SplitData

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

namespace NoFourMUBs.KernelAtlas.Seed1Precision96.Window0311
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed1Check

theorem splitBlock10 : runFour T4_10 splitSuffix10 = some splitSuffix11 := by
  first
  | exact (show ∀ tail : List Nat, runFour T4_10 (piece10 ++ tail) = some tail from by
      intro tail
      rfl) splitSuffix11
  | decide +kernel

end NoFourMUBs.KernelAtlas.Seed1Precision96.Window0311
