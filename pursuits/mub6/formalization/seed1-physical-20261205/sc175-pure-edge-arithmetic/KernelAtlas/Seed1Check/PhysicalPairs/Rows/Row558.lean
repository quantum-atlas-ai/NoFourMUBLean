import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row558

private def oHint (j : Nat) : Nat := (if j < 603 then (if j < 601 then (if j < 600 then (if j = 599 then 0x4416d0c9cea837c5b2558c2a2a75f60069c else 0) else (if j = 600 then 0x49168005f6ac7615ea5b8f2a1a7df107679 else 0)) else (if j < 602 then (if j = 601 then 0x4853d1b98fadf815565283284ad6330068a else 0) else (if j = 602 then 0x4b92d0e5c2b538f50a3e88655b563000687 else 0))) else (if j < 605 then (if j < 604 then (if j = 603 then 0x5250f17579bab95562317c647ba66f00670 else 0) else (if j = 604 then 0x4a91e2ed68ae39443e5f7ea5fb7e3400697 else 0)) else (if j < 606 then (if j = 605 then 0x4e9111558eb9b8c4f24a81661b6e5a00668 else 0) else (if j < 607 then (if j = 606 then 0x4c91d1c970b43934ce617fa7bb763800674 else 0) else (if j = 607 then 0x56cd835143baba243a2d72217c569e0066f else 0)))))

private def uHint (j : Nat) : Nat := (if j < 768 then (if j < 751 then (if j < 711 then (if j = 658 then 0x800016b1a7a189ecca52961a69b5645f2b6 else 0) else (if j < 712 then (if j = 711 then 0x80001ac5718f28e65d74557298662e7a94e else 0) else (if j = 712 then 0x8000191964a129971d6854713852357d15c else 0))) else (if j < 764 then (if j < 763 then (if j = 751 then 0x8004bffcc45d6a54f9e161af688a137257f else 0) else (if j = 763 then 0x80001bc9bb736a66394a4fb3c85e2d7cd4d else 0)) else (if j < 765 then (if j = 764 then 0x80001e0dca4c68d5759055b3f89e187694f else 0) else (if j = 765 then 0x80001d9e133f2bc5b15b4ff3b886277b150 else 0)))) else (if j < 772 then (if j < 770 then (if j < 769 then (if j = 768 then 0x80001999a890a9e7313d4df268363680d5a else 0) else (if j = 769 then 0x80001c9d7d75a5d5d1ae5a32e8a61a74d50 else 0)) else (if j < 771 then (if j = 770 then 0x80001a91808be576d59856f1788a2279163 else 0) else (if j = 771 then 0x800018eda894a8870d785270e85a397ed5d else 0))) else (if j < 776 then (if j < 775 then (if j = 772 then 0x800019e1da7868871d7750315856397f55d else 0) else (if j = 775 then 0x80001aa9b587e935f16a52329872337cd4a else 0)) else (if j < 777 then (if j = 776 then 0x80001af9b67ea5c6819054f1f87e1f7b161 else 0) else (if j = 777 then 0x80001a69f37d2906bd394f32983a268155f else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 558 oHint uHint (558+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 558 oHint uHint (558+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 558 oHint uHint (558+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 558 oHint uHint (558+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 558 oHint uHint (558+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 558 oHint uHint (558+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 558 oHint uHint (558+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 558 oHint uHint (558+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 558 oHint uHint (558+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 558 oHint uHint (558+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 558 oHint uHint (558+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 558 oHint uHint (558+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 558 oHint uHint (558+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 558 oHint uHint (558+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 558 oHint uHint (558+k)) 224 1 := by
  decide +kernel


theorem checked : Rows 558 559 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224))))

end Row558

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
