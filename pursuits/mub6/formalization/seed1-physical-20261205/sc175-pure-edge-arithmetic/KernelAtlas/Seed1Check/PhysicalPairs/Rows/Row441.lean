import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row441

private def oHint (j : Nat) : Nat := (if j < 587 then (if j < 585 then (if j = 584 then 0x7e6de36254c9c01bb2b7282b9ada25c24c8 else 0) else (if j = 585 then 0x6ab5800691ed882cbdfe006e1d3e3be1411 else 0)) else (if j < 724 then (if j = 587 then 0x87ab754626b4c0189f86306cd9f21abfce3 else 0) else (if j = 724 then 0x73ac767eff441c17eea57f9ad7e7ff664c2 else 0)))

private def uHint (j : Nat) : Nat := (if j < 670 then (if j < 616 then (if j < 611 then (if j < 609 then (if j = 608 then 0x8031c8b138896cda55226b9bd866b6f0c01 else 0) else (if j = 609 then 0x8031c93d027facfb1d2767dc6876beef801 else 0)) else (if j < 612 then (if j = 611 then 0x8031e9515e89a89a51146b1b188ec3ee401 else 0) else (if j = 612 then 0x803238fd5690e8ca95026c5b187ac8ecc01 else 0))) else (if j < 621 then (if j < 619 then (if j = 616 then 0x8033e989548feb9a78bf6a5a2882c1f3c01 else 0) else (if j = 619 then 0x8000192e665430e459e76ea8b5c18ba5a2c else 0)) else (if j < 623 then (if j = 621 then 0x800019865860ef8465be7327d5b98ea2633 else 0) else (if j < 628 then (if j = 623 then 0x8000183e234cb504f61767a815fd7bb3e1c else 0) else (if j = 628 then 0x80001879d74b7675ea04672766256eb6a20 else 0))))) else (if j < 675 then (if j < 672 then (if j < 671 then (if j = 670 then 0x80001a49e66d6b870d559c55b542a76fa81 else 0) else (if j = 671 then 0x800018d5f8477c57192a9cd384e2ef6aa8a else 0)) else (if j < 673 then (if j = 672 then 0x80011363ff3962183209899fc68e437ba0e else 0) else (if j < 674 then (if j = 673 then 0x8000152fe835a5e721cb8f1e86465272a34 else 0) else (if j = 674 then 0x800012dbd65de2874df78bde3682567462b else 0)))) else (if j < 677 then (if j < 676 then (if j = 675 then 0x80001397876123c795e58c1e869a4b70638 else 0) else (if j = 676 then 0x8000124b8e699ff82623899e16e64975624 else 0)) else (if j < 682 then (if j = 677 then 0x8000141b755de2375a0b8e1cf6aa4c71640 else 0) else (if j < 683 then (if j = 682 then 0x80001316ee8e22176a0e8d9ca6fe4b6725a else 0) else (if j = 683 then 0x80001376d59760a6ca2a8fdb47064b64e70 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 441 oHint uHint (441+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 441 oHint uHint (441+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 441 oHint uHint (441+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 441 oHint uHint (441+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 441 oHint uHint (441+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 441 oHint uHint (441+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 441 oHint uHint (441+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 441 oHint uHint (441+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 441 oHint uHint (441+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 441 oHint uHint (441+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 441 oHint uHint (441+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 441 oHint uHint (441+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 441 oHint uHint (441+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 441 oHint uHint (441+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 441 oHint uHint (441+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 441 oHint uHint (441+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 441 oHint uHint (441+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 441 oHint uHint (441+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 441 oHint uHint (441+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 441 oHint uHint (441+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 441 oHint uHint (441+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 441 oHint uHint (441+k)) 336 6 := by
  decide +kernel


theorem checked : Rows 441 442 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336)))))

end Row441

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
