import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row715

private def oHint (j : Nat) : Nat := (if j < 747 then (if j < 746 then (if j = 745 then 0x285e6d01e71c6d700790b16cb086dd11347 else 0) else (if j = 746 then 0x2460e9e7160d6b209768bc6bf006b40eb73 else 0)) else (if j < 748 then (if j = 747 then 0x3a5f5cc25e006aa1fb46a16c125a8429b0f else 0) else (if j = 748 then 0x30df9a9317006c612f31b86a11569c1a737 else 0)))

private def uHint (_ : Nat) : Nat := 0

private theorem pass000 :
    segment (fun k => checkPair 715 oHint uHint (715+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 715 oHint uHint (715+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 715 oHint uHint (715+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 715 oHint uHint (715+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 715 oHint uHint (715+k)) 64 4 := by
  decide +kernel


theorem checked : Rows 715 716 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064)))

end Row715

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
