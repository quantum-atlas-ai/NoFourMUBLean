import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row538

private def oHint (j : Nat) : Nat := (if j < 603 then (if j < 601 then (if j < 600 then (if j = 599 then 0x42d41005f6a2f995626887adfa0db4016c6 else 0) else (if j = 600 then 0x4c9530061ba37545d66d89ad19d9b213e91 else 0)) else (if j < 602 then (if j = 601 then 0x475150e9bda679c5026d7eacca65e7006b7 else 0) else (if j = 602 then 0x4c508005f7ae7aa4c25085293af5e000ab8 else 0))) else (if j < 605 then (if j < 604 then (if j = 603 then 0x534f509dafb1bab51a4d79e8cb3a1b006a1 else 0) else (if j = 604 then 0x4a8f72159aa67b33da787b2a7b15e1006c7 else 0)) else (if j < 606 then (if j = 605 then 0x4e4f0069c2b0ba249a6f7dab6aea0000699 else 0) else (if j < 607 then (if j = 606 then 0x4b4fa0dd9fabfaa46a8c7c2d5ae9de006a3 else 0) else (if j = 607 then 0x588c228981af3b53de4f6ee6cbf63c0069f else 0)))))

private def uHint (j : Nat) : Nat := (if j < 645 then (if j < 639 then (if j = 576 then 0x8000199e1295d7b62a2aaa58f8a5485dee2 else 0) else (if j < 640 then (if j = 639 then 0x8039b5dd3d6b58a843ff970c54aded777e8 else 0) else (if j = 640 then 0x8037e65d417094088fff904f44b9f2753d5 else 0))) else (if j < 671 then (if j < 658 then (if j = 645 then 0x8038a6a55270d507c3ff924d64ddf2773da else 0) else (if j = 658 then 0x80001671b4a047ad864da01909a9445bed2 else 0)) else (if j < 758 then (if j = 671 then 0x803ff3328e6f73483da3dae2564c938f210 else 0) else (if j = 758 then 0x80001671cda16796cde576df19be5773d9c else 0))))

private theorem pass000 :
    segment (fun k => checkPair 538 oHint uHint (538+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 538 oHint uHint (538+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 538 oHint uHint (538+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 538 oHint uHint (538+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 538 oHint uHint (538+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 538 oHint uHint (538+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 538 oHint uHint (538+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 538 oHint uHint (538+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 538 oHint uHint (538+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 538 oHint uHint (538+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 538 oHint uHint (538+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 538 oHint uHint (538+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 538 oHint uHint (538+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 538 oHint uHint (538+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 538 oHint uHint (538+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 538 oHint uHint (538+k)) 240 5 := by
  decide +kernel


theorem checked : Rows 538 539 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 pass240))))

end Row538

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
