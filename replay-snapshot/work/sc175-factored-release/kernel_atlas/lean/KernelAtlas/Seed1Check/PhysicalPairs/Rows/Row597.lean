import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row597

private def oHint (j : Nat) : Nat := (if j < 639 then (if j = 638 then 0x83f2b3b6f745bff7c90845f5762af5471f5 else 0) else (if j = 639 then 0x81b3737f123efff8050948b4f61309479e4 else 0))

private def uHint (j : Nat) : Nat := (if j < 692 then (if j < 635 then (if j < 627 then (if j = 624 then 0x800015ce4989cf5c2e1d52e508410db0289 else 0) else (if j < 629 then (if j = 627 then 0x800015ea2e950efc7df25224887d0ab367c else 0) else (if j = 629 then 0x80001522088dd00d821350645830e8bf28b else 0))) else (if j < 689 then (if j < 688 then (if j = 635 then 0x800012df9e625e0929ee68a3186e9144670 else 0) else (if j = 688 then 0x800013fb78731dc8e5a4656338769446e6c else 0)) else (if j < 690 then (if j = 689 then 0x8000130b9a79da19a5ab6223989a8347279 else 0) else (if j = 690 then 0x8000116b5c991ad9e9b961e358ce904666a else 0)))) else (if j < 695 then (if j < 693 then (if j = 692 then 0x800012af4896567a41b8612238de6c4be89 else 0) else (if j < 694 then (if j = 693 then 0x8000141f22815ba991b165a26886804b278 else 0) else (if j = 694 then 0x80001452df919e18f5a96762787a9447e6d else 0))) else (if j < 697 then (if j < 696 then (if j = 695 then 0x8000140299b0db79818c632248b28e4b26d else 0) else (if j = 696 then 0x800012834c8a1be945d8666268aa8943e80 else 0)) else (if j < 702 then (if j = 697 then 0x8000142f4b6a98c9aa036ba1988a5444ab2 else 0) else (if j = 702 then 0x800014ba6fa79aa8d5e56b20e8a671412aa else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 597 oHint uHint (597+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 597 oHint uHint (597+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 597 oHint uHint (597+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 597 oHint uHint (597+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 597 oHint uHint (597+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 597 oHint uHint (597+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 597 oHint uHint (597+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 597 oHint uHint (597+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 597 oHint uHint (597+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 597 oHint uHint (597+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 597 oHint uHint (597+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 597 oHint uHint (597+k)) 176 10 := by
  decide +kernel


theorem checked : Rows 597 598 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176))))

end Row597

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
