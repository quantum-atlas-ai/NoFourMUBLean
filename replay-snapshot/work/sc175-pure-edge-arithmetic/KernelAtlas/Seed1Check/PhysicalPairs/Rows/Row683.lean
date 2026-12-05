import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row683

private def oHint (j : Nat) : Nat := (if j < 748 then (if j < 706 then (if j = 701 then 0x3ad8df6c6263f0c0072597e4f4fb06166d8 else 0) else (if j < 747 then (if j = 706 then 0x3e591f550a35311007379865c52ed3172e8 else 0) else (if j = 747 then 0x445adc1273006dd2bafa9f63e5929e1aaef else 0))) else (if j < 750 then (if j < 749 then (if j = 748 then 0x3d9b2ac2f9006f81eee3aca2b50ea91030d else 0) else (if j = 749 then 0x3cdc76ffed006b838ebbb321b4de8e0ff23 else 0)) else (if j < 751 then (if j = 750 then 0x4fdd145bff2f26b5c258ac5fe5e66d29acd else 0) else (if j = 751 then 0x599c541bff3267e6262daf5ca6b26d312a3 else 0))))

private def uHint (j : Nat) : Nat := (if j < 710 then (if j = 692 then 0x800015c27f92d5db618d63e199e969a99be else 0) else (if j = 710 then 0x800017ca266e1008471499ef2255df7f634 else 0))

private theorem pass000 :
    segment (fun k => checkPair 683 oHint uHint (683+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 683 oHint uHint (683+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 683 oHint uHint (683+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 683 oHint uHint (683+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 683 oHint uHint (683+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 683 oHint uHint (683+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 683 oHint uHint (683+k)) 96 4 := by
  decide +kernel


theorem checked : Rows 683 684 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096)))

end Row683

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
