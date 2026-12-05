import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row643

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 705 then (if j < 692 then (if j < 689 then (if j = 670 then 0x80001aba8e81d9434253a6aae65dbc6ddbf else 0) else (if j < 690 then (if j = 689 then 0x803e532e8b81983ffd1d78917810befba5f else 0) else (if j = 690 then 0x803f6222279e592ffd437c9227f8b9fbe53 else 0))) else (if j < 695 then (if j < 693 then (if j = 692 then 0x803ff3f9f8a3146fe13c7ad1d7d8d7fee3e else 0) else (if j = 693 then 0x803e741e0c8f981fcd387b5227f8cbffe35 else 0)) else (if j < 703 then (if j = 695 then 0x803f254540bc160f8d3b809257ccceffe2d else 0) else (if j = 703 then 0x803f87484fc916deb1a18413e7b0e7ffdf3 else 0)))) else (if j < 766 then (if j < 746 then (if j < 745 then (if j = 705 then 0x803e07e483b754fe79b981d3d7b900ffddf else 0) else (if j = 745 then 0x80360a6001b8d88be20086d807b547dc1ce else 0)) else (if j < 750 then (if j = 746 then 0x80304bf401a49b9a2629899ab7c574c21c9 else 0) else (if j = 750 then 0x802e0ffc1e53a0b902478f1b780175b81ae else 0))) else (if j < 774 then (if j < 773 then (if j = 766 then 0x800014ae864ba4ba7a3a60e4c5ae409be1f else 0) else (if j = 773 then 0x803c241a5c7a945f8597819727419cffd2a else 0)) else (if j < 779 then (if j = 774 then 0x803c72ea1d90d62fb5a181182715adffd14 else 0) else (if j = 779 then 0x80001452a15c261a81db5f64b5b23f99230 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 643 oHint uHint (643+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 643 oHint uHint (643+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 643 oHint uHint (643+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 643 oHint uHint (643+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 643 oHint uHint (643+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 643 oHint uHint (643+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 643 oHint uHint (643+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 643 oHint uHint (643+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 643 oHint uHint (643+k)) 128 12 := by
  decide +kernel


theorem checked : Rows 643 644 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128))))

end Row643

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
