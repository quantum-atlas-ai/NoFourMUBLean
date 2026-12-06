import MUB6Joint.SecondArithmetic.Precision96.Window0604.Part03Split00
import MUB6Joint.SecondArithmetic.Precision96.Window0604.Part03Split01
import MUB6Joint.SecondArithmetic.Precision96.Window0604.Part03Split02
import MUB6Joint.SecondArithmetic.Precision96.Window0604.Part03Split03
import MUB6Joint.SecondArithmetic.Precision96.Window0604.Part03Split04
import MUB6Joint.SecondArithmetic.Precision96.Window0604.Part03Split05
import MUB6Joint.SecondArithmetic.Precision96.Window0604.Part03Split06
import MUB6Joint.SecondArithmetic.Precision96.Window0604.Part03Split07
import MUB6Joint.SecondArithmetic.Precision96.Window0604.Part03Split08
import MUB6Joint.SecondArithmetic.Precision96.Window0604.Part03Split09
import MUB6Joint.SecondArithmetic.Precision96.Window0604.Part03Split10
import MUB6Joint.SecondArithmetic.Precision96.Window0604.Part03Split11

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

namespace NoFourMUBs.KernelAtlas.Seed1Precision96.Window0604
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed1Check

private theorem splitPrepend {f : CT → List Nat → Option (List Nat)} {v : CT} {vs : List CT}
    {start next final : List Nat} (first : f v start = some next)
    (rest : allH vs f next = some final) : allH (v :: vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

theorem block03 : runRoot T3_3 suffix03 = some suffix04 := by
  rw [← split_original]
  change allH L4 runFour splitSuffix00 = some suffix04
  exact splitPrepend splitBlock00 (splitPrepend splitBlock01 (splitPrepend splitBlock02 (splitPrepend splitBlock03 (splitPrepend splitBlock04 (splitPrepend splitBlock05 (splitPrepend splitBlock06 (splitPrepend splitBlock07 (splitPrepend splitBlock08 (splitPrepend splitBlock09 (splitPrepend splitBlock10 (splitPrepend splitBlock11 (by rfl))))))))))))

end NoFourMUBs.KernelAtlas.Seed1Precision96.Window0604
