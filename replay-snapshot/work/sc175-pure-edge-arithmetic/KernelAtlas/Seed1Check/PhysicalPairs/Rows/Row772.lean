import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row772

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 780 then (if j < 779 then (if j = 778 then 0x803ff4dab96e95eb3a30f4dd7291f652a74 else 0) else (if j = 779 then 0x803ff4371f72d65bcdb9f15df1960653aa7 else 0)) else (if j < 781 then (if j = 780 then 0x803ff4b6aa87997a11f4f81ea1c9f657e70 else 0) else (if j = 781 then 0x803ff57adc71564aa1fbeb5eb1ea1450a99 else 0)))

private theorem pass000 :
    segment (fun k => checkPair 772 oHint uHint (772+k)) 0 11 := by
  decide +kernel


theorem checked : Rows 772 773 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using pass000

end Row772

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
