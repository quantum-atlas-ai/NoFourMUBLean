import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row769

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 780 then (if j < 779 then (if j = 778 then 0x803ff50add6395bae247f71b92f1f445ea9 else 0) else (if j = 779 then 0x803ff4673b6a163b69cef0dbf23204482d6 else 0)) else (if j < 781 then (if j = 780 then 0x803ff4ded47c9909be0af99ce231f34aaa7 else 0) else (if j < 782 then (if j = 781 then 0x803ff5970266d5da5612ee5c62621342ecf else 0) else (if j = 782 then 0x803ff572f87d999945d2f09dc19e13482cb else 0))))

private theorem pass000 :
    segment (fun k => checkPair 769 oHint uHint (769+k)) 0 14 := by
  decide +kernel


theorem checked : Rows 769 770 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using pass000

end Row769

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
