import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row479

private def oHint (j : Nat) : Nat := (if j < 696 then (if j < 635 then (if j = 634 then 0x20d648a9a38a99119fffb31a5fa4b019a76 else 0) else (if j < 691 then (if j = 635 then 0x2794685dba8ad9c1efdba71a2ffca01c699 else 0) else (if j = 691 then 0x211397a5d39196f203ffa91aaff8c01368e else 0))) else (if j < 699 then (if j = 696 then 0x32d1d6ddf99799227fb498994ffcd22169f else 0) else (if j < 702 then (if j = 699 then 0x3c90a665f39899833f9e91186ffcd3236c4 else 0) else (if j = 702 then 0x444fb59613a4d98353808a576ffcf329eb8 else 0))))

private def uHint (j : Nat) : Nat := (if j < 549 then (if j < 537 then (if j < 506 then (if j < 504 then (if j = 503 then 0x800019193f64e808764b739e97963e91ddf else 0) else (if j < 505 then (if j = 504 then 0x800019558264e3c8be2b781fe72634951d4 else 0) else (if j = 505 then 0x80001805597866685a4a6e1ef76a56921e0 else 0))) else (if j < 532 then (if j < 531 then (if j = 506 then 0x80001899a86d64c7525b795f87064a905d7 else 0) else (if j = 531 then 0x800014dea15e5fda0a3258e3c8419698656 else 0)) else (if j < 533 then (if j = 532 then 0x800015be555ca2b90a5d5623a7edb895267 else 0) else (if j = 533 then 0x800014528b5be05a5e5957233865879a265 else 0)))) else (if j < 545 then (if j < 541 then (if j < 540 then (if j = 537 then 0x80001a65976f9d67566b6d9db95da891a30 else 0) else (if j = 540 then 0x80001989b57ba1569a43701c2965a990e3d else 0)) else (if j < 543 then (if j = 541 then 0x800019454272a2f7ca8671dd8895c09562d else 0) else (if j = 543 then 0x80001642354e62f9368850637811bd95a73 else 0))) else (if j < 547 then (if j < 546 then (if j = 545 then 0x8000169dfa5a65084e9253a2f7c9d093279 else 0) else (if j = 546 then 0x8000166e595f61390e3a56e34805bd9625b else 0)) else (if j < 548 then (if j = 547 then 0x800017323c5ae15816755423b7b1d192e70 else 0) else (if j = 548 then 0x800017d5f659a2c76ea653233789dd91683 else 0))))) else (if j < 593 then (if j < 553 then (if j < 550 then (if j = 549 then 0x800016522068e2c85a685962d7c5c193e6f else 0) else (if j < 552 then (if j = 550 then 0x800015e6535d5f994a7555a31811a796a75 else 0) else (if j = 552 then 0x800017c21a4c61084aa44e6397d1d59367b else 0))) else (if j < 575 then (if j < 557 then (if j = 553 then 0x800018060b5a9ea8129d5362f7b9d192a80 else 0) else (if j = 557 then 0x80001839ec662097b67b661e18a5c392e54 else 0)) else (if j < 576 then (if j = 575 then 0x8000186a557694772aa2a1e3b8250a7a23f else 0) else (if j = 576 then 0x8000180a657d5477e2619e63585d0f76e4c else 0)))) else (if j < 645 then (if j < 638 then (if j < 636 then (if j = 593 then 0x8037e5c5b4a3c48ffe00562537ea7f9c561 else 0) else (if j = 636 then 0x800019296e815c5a49e9a3d799e10e9aa07 else 0)) else (if j < 639 then (if j = 638 then 0x80001955b86ce24afd5ba0570a192d995f9 else 0) else (if j = 639 then 0x800018e5926aa41b09849c970a29219ba04 else 0))) else (if j < 707 then (if j < 658 then (if j = 645 then 0x80001a097677d90a8df6aa1799a11498204 else 0) else (if j = 658 then 0x800015ea02750cac8abda4e177911c75276 else 0)) else (if j < 710 then (if j = 707 then 0x80001891529596b9ea4ca65789ad009ca10 else 0) else (if j = 710 then 0x8000193d199c0d1962fdb49728dcff96e29 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 479 oHint uHint (479+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 479 oHint uHint (479+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 479 oHint uHint (479+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 479 oHint uHint (479+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 479 oHint uHint (479+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 479 oHint uHint (479+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 479 oHint uHint (479+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 479 oHint uHint (479+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 479 oHint uHint (479+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 479 oHint uHint (479+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 479 oHint uHint (479+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 479 oHint uHint (479+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 479 oHint uHint (479+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 479 oHint uHint (479+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 479 oHint uHint (479+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 479 oHint uHint (479+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 479 oHint uHint (479+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 479 oHint uHint (479+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 479 oHint uHint (479+k)) 288 16 := by
  decide +kernel


theorem checked : Rows 479 480 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288)))))

end Row479

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
