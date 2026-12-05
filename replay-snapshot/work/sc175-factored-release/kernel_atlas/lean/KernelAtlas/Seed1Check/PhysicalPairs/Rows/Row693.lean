import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row693

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j = 708 then 0x803f27394487057ffe8938a2091190fdd2e else 0)

private theorem pass000 :
    segment (fun k => checkPair 693 oHint uHint (693+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 693 oHint uHint (693+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 693 oHint uHint (693+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 693 oHint uHint (693+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 693 oHint uHint (693+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 693 oHint uHint (693+k)) 80 10 := by
  decide +kernel


theorem checked : Rows 693 694 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080)))

end Row693

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
