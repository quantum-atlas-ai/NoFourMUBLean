import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row717

private def oHint (j : Nat) : Nat := (if j < 748 then (if j < 746 then (if j = 745 then 0x2062fca22c102b7007b4ba6fb016ed00746 else 0) else (if j < 747 then (if j = 746 then 0x2025096b4a0a68410372b9ef4006b607766 else 0) else (if j = 747 then 0x38e28d02520068922f579daed29286256f4 else 0))) else (if j < 750 then (if j < 749 then (if j = 748 then 0x2ca35b22f50069e13358b02f5142a01631a else 0) else (if j = 749 then 0x32a2868bff0aa71372ecb76892428a18f2a else 0)) else (if j < 751 then (if j = 750 then 0x47a0f423ff3763d59e7bb0a4340e702ead5 else 0) else (if j = 751 then 0x4adff4bbff2966a55272b8e1747a7e2cac3 else 0))))

private def uHint (_ : Nat) : Nat := 0

private theorem pass000 :
    segment (fun k => checkPair 717 oHint uHint (717+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 717 oHint uHint (717+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 717 oHint uHint (717+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 717 oHint uHint (717+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 717 oHint uHint (717+k)) 64 2 := by
  decide +kernel


theorem checked : Rows 717 718 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064)))

end Row717

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
