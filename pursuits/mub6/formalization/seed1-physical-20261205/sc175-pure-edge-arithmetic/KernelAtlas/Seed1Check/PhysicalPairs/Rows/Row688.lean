import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row688

private def oHint (j : Nat) : Nat := (if j < 718 then (if j < 714 then (if j = 713 then 0xc9981c3e351abb010a83cb08ea3308006b9 else 0) else (if j = 714 then 0xba57ab6a9f0079d3b617ba8aab42e214e6f else 0)) else (if j < 723 then (if j = 718 then 0xc3dc6b129e0075236e8dc1ce5976cc092cb else 0) else (if j = 723 then 0xc3e03a5f160073033a6fbed038deb70a6ef else 0)))

private def uHint (_ : Nat) : Nat := 0

private theorem pass000 :
    segment (fun k => checkPair 688 oHint uHint (688+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 688 oHint uHint (688+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 688 oHint uHint (688+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 688 oHint uHint (688+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 688 oHint uHint (688+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 688 oHint uHint (688+k)) 80 15 := by
  decide +kernel


theorem checked : Rows 688 689 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080)))

end Row688

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
