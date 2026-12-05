import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row704

private def oHint (j : Nat) : Nat := (if j < 717 then (if j < 714 then (if j = 713 then 0xca1d4cf2a105f26092e1ce16156ad30073a else 0) else (if j = 714 then 0xaf9dcba2d3006ee42e60ba1557768726ac7 else 0)) else (if j < 718 then (if j = 717 then 0xce618baeb710af116aeec79944aebe00765 else 0) else (if j < 723 then (if j = 718 then 0xbde03ac6f2006c53c2bbbcd8a5fe9315b1d else 0) else (if j = 723 then 0xc323e95f86006ad38aa7bdd9f56a7e11f4e else 0))))

private def uHint (_ : Nat) : Nat := 0

private theorem pass000 :
    segment (fun k => checkPair 704 oHint uHint (704+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 704 oHint uHint (704+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 704 oHint uHint (704+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 704 oHint uHint (704+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 704 oHint uHint (704+k)) 64 15 := by
  decide +kernel


theorem checked : Rows 704 705 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064)))

end Row704

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
