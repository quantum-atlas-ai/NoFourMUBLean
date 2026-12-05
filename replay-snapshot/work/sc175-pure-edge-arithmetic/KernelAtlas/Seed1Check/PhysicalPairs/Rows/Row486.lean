import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row486

private def oHint (j : Nat) : Nat := (if j < 697 then (if j < 691 then (if j < 688 then (if j < 634 then (if j = 633 then 0x1cd9e889a87d9812cbffaedf1ea8d012676 else 0) else (if j < 635 then (if j = 634 then 0x20d88925a877da0203ffb71cce84cd1926d else 0) else (if j = 635 then 0x2115a8c9cc765a11dbffac1c7f84aa13a95 else 0))) else (if j < 689 then (if j = 688 then 0x3093c791f183dc01d3d99d59bffcd81f287 else 0) else (if j < 690 then (if j = 689 then 0x28562729d0875922a3ffa0db7fbcec14683 else 0) else (if j = 690 then 0x23950655f88f1712f7fc98dd0ffcef0ce95 else 0)))) else (if j < 694 then (if j < 692 then (if j = 691 then 0x2155c7f9e67d17f26fffacdd1ed0e112e82 else 0) else (if j < 693 then (if j = 692 then 0x32d2d53217961693d7dc8e1acffd2110aa5 else 0) else (if j = 693 then 0x36934632088a5a032bca9299effcfb1b29e else 0))) else (if j < 695 then (if j = 694 then 0x3c124656258c5bf29fa38f597ffcf325293 else 0) else (if j < 696 then (if j = 695 then 0x4612049636a0da13f37d80191ffd3126698 else 0) else (if j = 696 then 0x28d206d62084994233eb9d1b4ffcd61329f else 0))))) else (if j < 704 then (if j < 701 then (if j < 698 then (if j = 697 then 0x299356fded8017c31fffa21b4f98e40deab else 0) else (if j < 699 then (if j = 698 then 0x3651977df8795b7283dc9b18cffcd51aab2 else 0) else (if j = 699 then 0x3390b6462f82d9830bcd949aaffcdb15abf else 0))) else (if j < 702 then (if j = 701 then 0x4210a6da138a5ce283958dd8affcde28eac else 0) else (if j < 703 then (if j = 702 then 0x3bcfa546509199d32fa88c99affd021caaf else 0) else (if j = 703 then 0x479063d64da559246b777cd96ffd2e20eba else 0)))) else (if j < 745 then (if j < 705 then (if j = 704 then 0x5010644240a65b24075e7d979ffd2c2e2a3 else 0) else (if j < 706 then (if j = 705 then 0x45cf152a259719a3db9b87584ffd0a1eeca else 0) else (if j = 706 then 0x524f6625d1a25c63437f82d62ffd0430ebd else 0))) else (if j < 746 then (if j = 745 then 0x538f03c225b21a646f5d79173ffd2b2aeca else 0) else (if j < 747 then (if j = 746 then 0x638f62b5eecfdb84fb2e6b150ffd5137ed0 else 0) else (if j = 747 then 0x5c8e96a12bbddc13a7847953cffd14336f1 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 593 then (if j < 541 then (if j < 531 then (if j < 505 then (if j < 504 then (if j = 503 then 0x800019014f61678866597c1b977a1b8fe1f else 0) else (if j = 504 then 0x800019358d60e3c8a23e809cd7160d93215 else 0)) else (if j < 506 then (if j = 505 then 0x8000180d6572a6284e5876dbd7563090a21 else 0) else (if j < 509 then (if j = 506 then 0x80001899aa68e487726781dc86fa248ea17 else 0) else (if j = 509 then 0x8000186db14a2e5592b08bdb5c115c51e6e else 0)))) else (if j < 533 then (if j < 532 then (if j = 531 then 0x800014de8a619f89f6475b61b8b97697275 else 0) else (if j = 532 then 0x800015b2455f6249067058a178699594688 else 0)) else (if j < 537 then (if j = 533 then 0x80001452785f202a426a58e148e16899282 else 0) else (if j < 540 then (if j = 537 then 0x80001a059e771dd7266571da29ed918e25a else 0) else (if j = 540 then 0x80001941b8816196764173d899f9948d667 else 0))))) else (if j < 549 then (if j < 545 then (if j < 543 then (if j = 541 then 0x80001909557a6297827c7699992da491e5c else 0) else (if j = 543 then 0x8000162228526289269852a148899b94e93 else 0)) else (if j < 547 then (if j = 545 then 0x80001679f55c647856a255a0a849ab92a9c else 0) else (if j < 548 then (if j = 547 then 0x8000170a305d60e8228557215829ad92692 else 0) else (if j = 548 then 0x8000179df35b22678ab35560c805b7912a9 else 0)))) else (if j < 553 then (if j < 550 then (if j = 549 then 0x800016361869a2486e785ba098459c93a91 else 0) else (if j < 552 then (if j = 550 then 0x800015ce475fdf79428357a0e8918695e94 else 0) else (if j = 552 then 0x80001786124fe0c84ab151214849b29329e else 0))) else (if j < 557 then (if j = 553 then 0x800017be095c9ea81ea75520f82db192a9c else 0) else (if j < 592 then (if j = 557 then 0x80001809f06d20977a766ada4935aa9067e else 0) else (if j = 592 then 0x8036d51da69cc2affe725da2775646a75a3 else 0)))))) else (if j < 627 then (if j < 622 then (if j < 619 then (if j < 607 then (if j = 593 then 0x803785cdbf9f85dffdf0592157e6569e1b7 else 0) else (if j = 607 then 0x803ffa8c8876dadaf6876868d71dc9b5972 else 0)) else (if j < 620 then (if j = 619 then 0x803ff9092d6c1f6c1dddaaea0592334b1f3 else 0) else (if j < 621 then (if j = 620 then 0x803ff965067d1fbc5d90aea99506584c1e6 else 0) else (if j = 621 then 0x803ff988e9895f1c7177a3aae5ae41495f5 else 0)))) else (if j < 624 then (if j < 623 then (if j = 622 then 0x803ff81cac7d22fdd9a6a5ab15864545a04 else 0) else (if j = 623 then 0x803ff828d267e43c761bab2ba52e304b1f7 else 0)) else (if j < 625 then (if j = 624 then 0x803ff8bcf3709e2e31a3ada975825444df1 else 0) else (if j < 626 then (if j = 625 then 0x803ff7d06d6ca62e0df8adaba4e255479ed else 0) else (if j = 626 then 0x803ff9646e89a21d3d92a86c050a5b491e4 else 0))))) else (if j < 639 then (if j < 629 then (if j < 628 then (if j = 627 then 0x803ff940a18e9d9eb93da6aa55a260435f2 else 0) else (if j = 628 then 0x803ff8545676e40d8e0aa46d55763545df7 else 0)) else (if j < 636 then (if j = 629 then 0x803ff81c727b217f619ba8eab5825b41df9 else 0) else (if j < 638 then (if j = 636 then 0x8000193d56851a5a7dfda952aab4d097a56 else 0) else (if j = 638 then 0x80001955a171a03b1576a4d23aecf495a45 else 0)))) else (if j < 707 then (if j < 645 then (if j = 639 then 0x800018f57e70a1cb159ba0929af8ea9824c else 0) else (if j < 658 then (if j = 645 then 0x80001a015f7c972abe0baf932a58db9564a else 0) else (if j = 658 then 0x800015aa1873cbfd02a8ad9ec824e0726a1 else 0))) else (if j < 708 then (if j = 707 then 0x800018c1389794da2e5cac924a84bd9a662 else 0) else (if j < 710 then (if j = 708 then 0x8000197ceba7486aded9b9d12a2c9e9ca69 else 0) else (if j = 710 then 0x800019710b9b4c99c2f1b715b94cdf97239 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 486 oHint uHint (486+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 486 oHint uHint (486+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 486 oHint uHint (486+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 486 oHint uHint (486+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 486 oHint uHint (486+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 486 oHint uHint (486+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 486 oHint uHint (486+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 486 oHint uHint (486+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 486 oHint uHint (486+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 486 oHint uHint (486+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 486 oHint uHint (486+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 486 oHint uHint (486+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 486 oHint uHint (486+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 486 oHint uHint (486+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 486 oHint uHint (486+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 486 oHint uHint (486+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 486 oHint uHint (486+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 486 oHint uHint (486+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 486 oHint uHint (486+k)) 288 9 := by
  decide +kernel


theorem checked : Rows 486 487 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288)))))

end Row486

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
