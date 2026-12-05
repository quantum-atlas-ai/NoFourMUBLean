import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row572

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 675 then (if j < 671 then (if j < 658 then (if j = 576 then 0x803ffa41ac7f57a66aad7520159e00bfdc6 else 0) else (if j < 670 then (if j = 658 then 0x803ff7f92477d7eacec7796245621fc057c else 0) else (if j = 670 then 0x803947159c7459f4cbff800f05ee1774bb0 else 0))) else (if j < 673 then (if j < 672 then (if j = 671 then 0x803c05dd905de2757fff83cc75de0c75bd5 else 0) else (if j = 672 then 0x8000160bba46e3b7dd7462f05859fc6e5a6 else 0)) else (if j < 674 then (if j = 673 then 0x800017b3e837e846bd1d5d31d8ae046a596 else 0) else (if j = 674 then 0x800015c7dd562487154a5eb1f8a9fd6ad95 else 0)))) else (if j < 678 then (if j < 676 then (if j = 675 then 0x8000162f7b5f26479d345e2f187212701a9 else 0) else (if j < 677 then (if j = 676 then 0x800014fb7d60e1d84d8e616e488207729a8 else 0) else (if j = 677 then 0x8000164fb849647785675e3058ca056d199 else 0))) else (if j < 681 then (if j < 679 then (if j = 678 then 0x800018cb9a3169a6dd245aef68ce166d99e else 0) else (if j = 679 then 0x800016cb5d5125e7d95a5d6db89218725ab else 0)) else (if j < 682 then (if j = 681 then 0x80001673736266871d3b5a2ef8da186ed9e else 0) else (if j = 682 then 0x8000153333766458095f5d6cf8961b745ac else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 572 oHint uHint (572+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 572 oHint uHint (572+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 572 oHint uHint (572+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 572 oHint uHint (572+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 572 oHint uHint (572+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 572 oHint uHint (572+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 572 oHint uHint (572+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 572 oHint uHint (572+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 572 oHint uHint (572+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 572 oHint uHint (572+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 572 oHint uHint (572+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 572 oHint uHint (572+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 572 oHint uHint (572+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 572 oHint uHint (572+k)) 208 3 := by
  decide +kernel


theorem checked : Rows 572 573 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment pass112 (append_segment pass128 pass144)) (append_segment (append_segment pass160 pass176) (append_segment pass192 pass208))))

end Row572

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
