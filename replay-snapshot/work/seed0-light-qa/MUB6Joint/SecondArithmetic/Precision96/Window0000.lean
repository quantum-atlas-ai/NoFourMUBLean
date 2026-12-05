import MUB6Joint.SecondArithmetic.Precision96.Window0000.Part00
import MUB6Joint.SecondArithmetic.Precision96.Window0000.Part01
import MUB6Joint.SecondArithmetic.Precision96.Window0000.Part02
import MUB6Joint.SecondArithmetic.Precision96.Window0000.Part03
import MUB6Joint.SecondArithmetic.Precision96.Window0000.Part04
import MUB6Joint.SecondArithmetic.Precision96.Window0000.Part05
import MUB6Joint.SecondArithmetic.Precision96.Window0000.Part06
import MUB6Joint.SecondArithmetic.Precision96.Window0000.Part07
import MUB6Joint.SecondArithmetic.Precision96.Window0000.Part08
import MUB6Joint.SecondArithmetic.Precision96.Window0000.Part09
import MUB6Joint.SecondArithmetic.Precision96.Window0000.Part10
import MUB6Joint.SecondArithmetic.Precision96.Window0000.Part11

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

namespace NoFourMUBs.KernelAtlas.Seed1Precision96.Window0000
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed1Check

private theorem prepend {f : CT → List Nat → Option (List Nat)} {v : CT} {vs : List CT}
    {start next final : List Nat} (first : f v start = some next)
    (rest : allH vs f next = some final) : allH (v :: vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private theorem finish : allH L3 runRoot suffix00 = some [] := by
  exact prepend block00 (prepend block01 (
    prepend block02 (
    prepend block03 (
    prepend block04 (
    prepend block05 (
    prepend block06 (
    prepend block07 (
    prepend block08 (
    prepend block09 (
    prepend block10 (
    prepend block11 (by rfl))))))))))))

theorem checked : subL cfg t2cfg leaf T1_0 T2_0 L3 L4 L5 suffix00 = true :=
  congrArg Option.isSome finish

#print axioms checked

end NoFourMUBs.KernelAtlas.Seed1Precision96.Window0000
