import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row723

private def oHint (j : Nat) : Nat := (if j < 748 then (if j < 746 then (if j = 745 then 0x35a4ec06022fe6b19f6d8dfa80069430edb else 0) else (if j < 747 then (if j = 746 then 0x33263922fb2964e24f3a9af670067b2e707 else 0) else (if j = 747 then 0x3ce54f158f17e551d782677ff18e4245ebb else 0))) else (if j < 750 then (if j < 749 then (if j = 748 then 0x30660cce45142700e79181bf00066734ae3 else 0) else (if j = 749 then 0x2924f737e608e6329328adf27006891bb38 else 0)) else (if j < 751 then (if j = 750 then 0x41e2841fff3963054699b3e83292752e6e3 else 0) else (if j = 751 then 0x3263e807bf006723130ca530f19a6f25303 else 0))))

private def uHint (_ : Nat) : Nat := 0

private theorem pass000 :
    segment (fun k => checkPair 723 oHint uHint (723+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 723 oHint uHint (723+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 723 oHint uHint (723+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 723 oHint uHint (723+k)) 48 12 := by
  decide +kernel


theorem checked : Rows 723 724 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048))

end Row723

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
