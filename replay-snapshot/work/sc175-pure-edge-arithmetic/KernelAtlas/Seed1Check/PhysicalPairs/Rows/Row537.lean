import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row537

private def oHint (j : Nat) : Nat := (if j < 603 then (if j < 601 then (if j < 600 then (if j = 599 then 0x4893e00616a8f835863d922b0aa990092aa else 0) else (if j = 600 then 0x5154e00633a93485e646922a5a71961927c else 0)) else (if j < 602 then (if j = 601 then 0x49108061dcaff9e4ea4c8a6b0b19bd006a4 else 0) else (if j = 602 then 0x5250a00616b4b8c4f6298f662b6dc20a69b else 0))) else (if j < 605 then (if j < 604 then (if j = 603 then 0x554e7005cdbb7ab5023284a6ebd1fa0168d else 0) else (if j = 604 then 0x4d0e516dbcb13bb3be5186a81bd9ba006b6 else 0)) else (if j < 606 then (if j = 605 then 0x510e9005e0b9f9b4865188e96b85d903682 else 0) else (if j < 607 then (if j = 606 then 0x4d8ea045c0b63b344266876b1bb5b70068e else 0) else (if j = 607 then 0x5a4b11e19dbafba3a23578a49c92230068e else 0)))))

private def uHint (j : Nat) : Nat := (if j < 710 then (if j < 670 then (if j = 658 then 0x80001689a5a4866dda45aa5889d4f763ad5 else 0) else (if j < 671 then (if j = 670 then 0x803ff45e6e81acf84591e1a267446d83a0b else 0) else (if j = 671 then 0x803ff30e7470b47851aae26197505985e1b else 0))) else (if j < 759 then (if j = 710 then 0x80352535917758b6dbff91d215a9d87577e else 0) else (if j < 762 then (if j = 759 then 0x8000160639a064d86960811e7a5a327b55f else 0) else (if j = 762 then 0x80001456af9f21dcc0787ddccaca4d83d32 else 0))))

private theorem pass000 :
    segment (fun k => checkPair 537 oHint uHint (537+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 537 oHint uHint (537+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 537 oHint uHint (537+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 537 oHint uHint (537+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 537 oHint uHint (537+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 537 oHint uHint (537+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 537 oHint uHint (537+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 537 oHint uHint (537+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 537 oHint uHint (537+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 537 oHint uHint (537+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 537 oHint uHint (537+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 537 oHint uHint (537+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 537 oHint uHint (537+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 537 oHint uHint (537+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 537 oHint uHint (537+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 537 oHint uHint (537+k)) 240 6 := by
  decide +kernel


theorem checked : Rows 537 538 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 pass240))))

end Row537

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
