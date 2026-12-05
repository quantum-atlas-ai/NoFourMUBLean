import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row036

private def oHint (j : Nat) : Nat := (if j < 620 then (if j < 508 then (if j < 460 then (if j < 440 then (if j < 84 then (if j = 83 then 0xaf3061ebf9007d57a5b013b0dbe8eaf08ed else 0) else (if j < 85 then (if j = 84 then 0xa9b1326b98007d3899b6126f9bd8edf2502 else 0) else (if j = 85 then 0xaab391c7ea023ff7919a02b28bc0e5fccf5 else 0))) else (if j < 458 then (if j = 440 then 0xc8ddf1df37af99d3d707537ff94d500e6d3 else 0) else (if j < 459 then (if j = 458 then 0xb9a13b418412e74c25f59e28a8ac01b8df0 else 0) else (if j = 459 then 0xbae04b299b17e5ec19e89e2828d801bd1da else 0)))) else (if j < 463 then (if j < 461 then (if j = 460 then 0xb821ba99a713675b423095a878f801bddee else 0) else (if j < 462 then (if j = 461 then 0xb8a2cb598a1ca69b3a07976968a801ba1fb else 0) else (if j = 462 then 0xba20aa81910f27dc660da127291001bc5d4 else 0))) else (if j < 464 then (if j = 463 then 0xbb216aed8d1b66abe9f89ea7a90001be1d3 else 0) else (if j < 465 then (if j = 464 then 0xb8212aa5990de7ebb62b99a838e401bc5ed else 0) else (if j = 465 then 0xb8223a6d871228cb9a339aa7a90801bd1e6 else 0))))) else (if j < 579 then (if j < 576 then (if j < 509 then (if j = 508 then 0xba20ab219413273bf1fb9c6818e401bc1e4 else 0) else (if j < 575 then (if j = 509 then 0xb8610abd8409694bd62e9aa7d8f001bc5ec else 0) else (if j = 575 then 0x23d3b7387cf856c7ea6e30c4eae985ffec3 else 0))) else (if j < 577 then (if j = 576 then 0x2852e668baf61a08a20a3c041ae59effe88 else 0) else (if j < 578 then (if j = 577 then 0x3653275c92e85928ca333988fab575ffe79 else 0) else (if j = 578 then 0x3352379495ef5727b66d32c6eb556dffe96 else 0)))) else (if j < 582 then (if j < 580 then (if j = 579 then 0x37d1e6c8d3ef1a487dfd3ec60b417cffe69 else 0) else (if j < 581 then (if j = 580 then 0x445247b0aee319588a283d4a6b1557ffe58 else 0) else (if j = 581 then 0x3411a6d8b8ea1b28ba0a3a06fb1990ffe62 else 0))) else (if j < 583 then (if j = 582 then 0x3b91b7d47ce356686a8230ca2b3968ffe76 else 0) else (if j < 619 then (if j = 583 then 0x4090f728cde5d968b2113bc85b6971ffe4e else 0) else (if j = 619 then 0xb4b190066fa565467ee1407d38ed76276da else 0)))))) else (if j < 646 then (if j < 626 then (if j < 623 then (if j < 621 then (if j = 620 then 0xb6b0600643ad6776aabd443b09659327eb0 else 0) else (if j < 622 then (if j = 621 then 0xb8f4402a56b36625dad0397ff8ad7f232e0 else 0) else (if j = 622 then 0xb132100650a1a636caf1483c184dad1eee3 else 0))) else (if j < 624 then (if j = 623 then 0xacb26006899a62c6eb05487b383d7c27aff else 0) else (if j < 625 then (if j = 624 then 0xb23010062aa1277752e1473a5925bd1eebd else 0) else (if j = 625 then 0xabf04006369b25e7ceec4e77e8adbd216da else 0)))) else (if j < 629 then (if j < 627 then (if j = 626 then 0xb47460062eb06526bee33f3d48ada21f2e3 else 0) else (if j < 628 then (if j = 627 then 0xb6b330060caee7e6b2e43f3da8d9cd176c7 else 0) else (if j = 628 then 0xab761006669ce216ef2541fdd7b59818f31 else 0))) else (if j < 630 then (if j = 629 then 0xaef13006129fa7378af74a3a189de1176d1 else 0) else (if j < 632 then (if j = 630 then 0xb5b5f1dee18f20d2cf8c34bff905531d721 else 0) else (if j = 632 then 0xb3f19006829be2061747467a4961b5196cf else 0))))) else (if j < 652 then (if j < 649 then (if j < 647 then (if j = 646 then 0x2b50d74853f019284a7531070b0179ffea5 else 0) else (if j < 648 then (if j = 647 then 0x38121694c0e91c2975d943c7daa982ffe56 else 0) else (if j = 648 then 0x43d156d0d6e49c1959d044c92b0166ffe42 else 0))) else (if j < 650 then (if j = 649 then 0x42d08650f2e31e19e99546c83b1d7effe27 else 0) else (if j < 651 then (if j = 650 then 0x3bd0476478e519c8e2473789cb0968ffe6b else 0) else (if j = 651 then 0x384f378877ecd647f2942fc7bbb560ffe8c else 0)))) else (if j < 655 then (if j < 653 then (if j = 652 then 0x42d067f082e8d7a7e27038097b8941ffe77 else 0) else (if j < 654 then (if j = 653 then 0x4ad067aca8dfd63912493a0b7b6d50ffe44 else 0) else (if j = 654 then 0x3ace76c4b7eb9a989a1b38c69bad7affe5e else 0))) else (if j < 656 then (if j = 655 then 0x4b4fa68cf9e01bba11a744096b796bffe1b else 0) else (if j < 657 then (if j = 656 then 0x4f0ed710d4e415599a203e8a0bd94cffe31 else 0) else (if j = 657 then 0x4c8e8710bae095da221c3a0b0bb55dffe2a else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 442 then (if j < 204 then (if j < 124 then (if j < 114 then (if j < 78 then (if j < 76 then (if j = 75 then 0x800019e6a25b9ab6922959e539911cb71eb else 0) else (if j = 76 then 0x8000172a7b73d868265f53e4c9851bb2a1d else 0)) else (if j < 113 then (if j = 78 then 0x8000144ee17cd1b9ce8d4ca5f970f1b3e51 else 0) else (if j = 113 then 0x80001701a49020370a927d21d9b1b98c991 else 0))) else (if j < 117 then (if j < 115 then (if j = 114 then 0x80001765d59ba6a59a1082224a1ddd82563 else 0) else (if j = 115 then 0x800018edc1b020553df188a2e9cdfb70d7a else 0)) else (if j < 118 then (if j = 117 then 0x800017a1cba35cd662588162d99ddb7cd92 else 0) else (if j < 122 then (if j = 118 then 0x800017f1cf961eb6326483e2b975d282d86 else 0) else (if j = 122 then 0x800017c98e8223575a687fa1a9cdaa8fd86 else 0))))) else (if j < 166 then (if j < 127 then (if j < 126 then (if j = 124 then 0x80001791dd97e1e6b61280a2d9f1cd8157f else 0) else (if j = 126 then 0x80001895be93a645e5f086e249fdd281568 else 0)) else (if j < 151 then (if j = 127 then 0x800017b602946395de0e842329c1d98156d else 0) else (if j < 165 then (if j = 151 then 0x800019e1346ca9274e39951825f25a989f0 else 0) else (if j = 165 then 0x80001c8cf3671f3742848f9a16f2148862d else 0)))) else (if j < 187 then (if j < 172 then (if j = 166 then 0x80001bd14d532296de8c9058d73a2b80e37 else 0) else (if j = 172 then 0x8039affe4a14a9a2e60c50a01ac5c4b8d6c else 0)) else (if j < 188 then (if j = 187 then 0x803ffd9a084724860dad39607ac5c3df925 else 0) else (if j < 200 then (if j = 188 then 0x803ffc91f44a67b705853f9e7a99cdd5557 else 0) else (if j = 200 then 0x800018c15e716df731fa92d825fe789b1d0 else 0)))))) else (if j < 255 then (if j < 245 then (if j < 240 then (if j < 231 then (if j = 204 then 0x80001955585ee7a87e3f9298c6065e94df7 else 0) else (if j = 231 then 0x8038559609267c68e1f9789d94b3ff3de1e else 0)) else (if j < 242 then (if j = 240 then 0x8039055d74347af9d63c7adf045fff39a27 else 0) else (if j = 242 then 0x80001d88d06d20e5ea8b8a99a73a108b62e else 0))) else (if j < 247 then (if j < 246 then (if j = 245 then 0x80001e0cf05360562aa99098f74a0b8862e else 0) else (if j = 246 then 0x80001b35a248a4f66a7d9198077e377da31 else 0)) else (if j < 252 then (if j = 247 then 0x80001aa98465e64626488d185792417fa27 else 0) else (if j < 254 then (if j = 252 then 0x80001c44df6da33732548ed9f7122486225 else 0) else (if j = 254 then 0x80001dd09c5de306ae968c1997221e86a33 else 0))))) else (if j < 373 then (if j < 261 then (if j < 259 then (if j = 255 then 0x80001db8bb57e446d2779059673a1d85e25 else 0) else (if j = 259 then 0x80001d250a6523e53a868e58974e1f81e43 else 0)) else (if j < 357 then (if j = 261 then 0x80001db52944e3f6028f9218678a1884a27 else 0) else (if j < 372 then (if j = 357 then 0x8000189e9c9c5de95c9185e28a494070623 else 0) else (if j = 372 then 0x800018ea8096e2d814b487a14a3d3b77e1d else 0)))) else (if j < 375 then (if j < 374 then (if j = 373 then 0x8000197a589d5d56855d8c20ea55526f21c else 0) else (if j = 374 then 0x800017e6a48fa15960b383e23a154276225 else 0)) else (if j < 418 then (if j = 375 then 0x800019927c985ea679338d215a314a71218 else 0) else (if j < 441 then (if j = 418 then 0x800263aead7206fffe3646de087934f05f5 else 0) else (if j = 441 then 0x800018a26e969e091ce58661ea1d4d72e23 else 0))))))) else (if j < 572 then (if j < 516 then (if j < 452 then (if j < 450 then (if j < 449 then (if j = 442 then 0x800018fe6b9f9647859189a20a3d5c6aa21 else 0) else (if j = 449 then 0x80001aa2469e5822f259975eea556f6960f else 0)) else (if j < 451 then (if j = 450 then 0x8000197e61979976c9978d615a155e6d21c else 0) else (if j = 451 then 0x800019ce3e9e17c51614909ffa456b6b218 else 0))) else (if j < 454 then (if j < 453 then (if j = 452 then 0x800019f646961f65bd7d8fe03a255671216 else 0) else (if j = 453 then 0x800019e250981ec465d18fdf9a356270a16 else 0)) else (if j < 455 then (if j = 454 then 0x80001a266c9c96140e3493607a296c69214 else 0) else (if j < 512 then (if j = 455 then 0x80001a46519e5133bea2971f1a258166613 else 0) else (if j = 512 then 0x8000132edc5bb8ccfc1c73e4f4ef1949e56 else 0))))) else (if j < 566 then (if j < 562 then (if j < 518 then (if j = 516 then 0x8000156a8d4d3958413d78a5351f1044259 else 0) else (if j = 518 then 0x8000157e8663b96894d07764e523084aa50 else 0)) else (if j < 564 then (if j = 562 then 0x803ff92b596ac986fa579e92064b0b52a7e else 0) else (if j < 565 then (if j = 564 then 0x803ff80f574c0fd77e96a6d1c62ee755286 else 0) else (if j = 565 then 0x803ff95b5d5e8c96c656a892660af348ea0 else 0)))) else (if j < 568 then (if j < 567 then (if j = 566 then 0x803ff83b614c8b47eeacaf5245c2f147ea0 else 0) else (if j = 567 then 0x803ffa53c46d8216fa0ca2d1664b134b688 else 0)) else (if j < 569 then (if j = 568 then 0x803ff9c3a8614706ae42ad11a5eafb446aa else 0) else (if j < 571 then (if j = 569 then 0x803ff9c77068c357566da892a5c7164429d else 0) else (if j = 571 then 0x803ff94b1774ca067a81a913c583073fabc else 0)))))) else (if j < 640 then (if j < 591 then (if j < 574 then (if j < 573 then (if j = 572 then 0x803ff8631e73cbb66ea2a09305c7094ea9b else 0) else (if j = 573 then 0x803ff9df5b7f09d58232a0d2e5f70746ead else 0)) else (if j < 588 then (if j = 574 then 0x803ff8cfa4690b65fa4aa651060ef54e6a5 else 0) else (if j = 588 then 0x8005233ed865b10eb8017523a58ae55424a else 0))) else (if j < 637 then (if j < 636 then (if j = 591 then 0x800015129662f9aa985977a4652f0849e54 else 0) else (if j = 636 then 0x8000185e5e9ee754957b6de41a524b86511 else 0)) else (if j < 638 then (if j = 637 then 0x800018f245a96424a5766de3aa96468510e else 0) else (if j < 639 then (if j = 638 then 0x8000187ea092e915511766a50a0a428c126 else 0) else (if j = 639 then 0x800017de738dea05995b6ae47a064188d2e else 0))))) else (if j < 645 then (if j < 642 then (if j < 641 then (if j = 640 then 0x800018d6549a6465fd516b243a3e388752e else 0) else (if j = 641 then 0x800018021e9e25e585ae6fa39a624182d24 else 0)) else (if j < 643 then (if j = 642 then 0x800018a617a2e3a4ddc873639a5a4382d13 else 0) else (if j < 644 then (if j = 643 then 0x800018b9f8a7e2255dc771e33a963d8091d else 0) else (if j = 644 then 0x80001931f6ada004b5e275e31a8e3c8190e else 0)))) else (if j < 707 then (if j < 703 then (if j = 645 then 0x800018fe659ae574d16d6f244a16458711a else 0) else (if j = 703 then 0x803ff1f5f4b195e7d7744764387cc38cf85 else 0)) else (if j < 708 then (if j = 707 then 0x800018124ba8e5d43da76e63fa964785506 else 0) else (if j < 709 then (if j = 708 then 0x800018ce0cb09f04f1db72633ab63482115 else 0) else (if j = 709 then 0x800017c604a86394fdf571e36a9a3e81915 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 36 oHint uHint (36+k)) 736 11 := by
  decide +kernel


theorem checked : Rows 36 37 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352))))) (append_segment (append_segment (append_segment (append_segment pass368 (append_segment pass384 pass400)) (append_segment pass416 (append_segment pass432 pass448))) (append_segment (append_segment pass464 (append_segment pass480 pass496)) (append_segment pass512 (append_segment pass528 pass544)))) (append_segment (append_segment (append_segment pass560 (append_segment pass576 pass592)) (append_segment pass608 (append_segment pass624 pass640))) (append_segment (append_segment pass656 (append_segment pass672 pass688)) (append_segment pass704 (append_segment pass720 pass736))))))

end Row036

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
