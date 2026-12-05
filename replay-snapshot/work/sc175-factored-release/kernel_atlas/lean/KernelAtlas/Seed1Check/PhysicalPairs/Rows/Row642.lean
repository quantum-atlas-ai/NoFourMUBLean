import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row642

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 692 then (if j < 671 then (if j = 670 then 0x80001b0a9f821812926aab2ce589c3659de else 0) else (if j = 671 then 0x800018f69e5fa6b3c248a9ecd5a1c6631dc else 0)) else (if j < 766 then (if j = 692 then 0x803f13b1fba7944ffd357cd37738d8ffa41 else 0) else (if j < 779 then (if j = 766 then 0x800014528f4b25fa82335f2774866f8fe45 else 0) else (if j = 779 then 0x800013f2aa5ba74a91d45da74496698de58 else 0))))

private theorem pass000 :
    segment (fun k => checkPair 642 oHint uHint (642+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 642 oHint uHint (642+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 642 oHint uHint (642+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 642 oHint uHint (642+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 642 oHint uHint (642+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 642 oHint uHint (642+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 642 oHint uHint (642+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 642 oHint uHint (642+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 642 oHint uHint (642+k)) 128 13 := by
  decide +kernel


theorem checked : Rows 642 643 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128))))

end Row642

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
