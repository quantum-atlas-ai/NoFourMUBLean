import KernelAtlas.Seed1Check.PhysicalPairs.ThresholdBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row310

private def oHint (j : Nat) : Nat := (if j < 591 then (if j < 519 then (if j < 514 then (if j < 509 then (if j = 460 then 0x82f325ac909a998ffdfd780c2e966488139 else 0) else (if j < 513 then (if j = 509 then 0x80b2c5c068989a0ffe1f768dee02668694c else 0) else (if j = 513 then 0xc52c3c056772cb0ffd1bc293d70899e71bd else 0))) else (if j < 515 then (if j = 514 then 0xc9ad2c2d5a6d8c7ffd1dc9d376e8bee5990 else 0) else (if j < 517 then (if j = 515 then 0xca2ecc753e6f8a5ffd40d3d2171c92e09af else 0) else (if j = 517 then 0xc76eac7d3473cbdffd20d2d376b862e3dda else 0)))) else (if j < 586 then (if j < 584 then (if j = 519 then 0xc9eeac153e6c4c9ffd43d792b710d1d897b else 0) else (if j < 585 then (if j = 584 then 0xaaa799fda886cccffcefa3979748f8c7210 else 0) else (if j = 585 then 0xb6e9bacd917c0e2ffce8acd6372cb0df5ef else 0))) else (if j < 589 then (if j < 587 then (if j = 586 then 0xb86a5b457c804abffd03b4d5c71096dc602 else 0) else (if j = 587 then 0xa967ba31948dc78ffd2ca4982734f2c5615 else 0)) else (if j < 590 then (if j = 589 then 0xbf2a4b758575901ffcc6b515f6b4afe79d0 else 0) else (if j = 590 then 0xc0eb8bb966774edffcdfbf56766c7fe89db else 0))))) else (if j < 641 then (if j < 595 then (if j < 592 then (if j = 591 then 0xc1ee1c75377b8b8ffd03c693e6d83ee820e else 0) else (if j < 594 then (if j = 592 then 0xc16b4bbd7e73522ffca2b616766070f0df2 else 0) else (if j = 594 then 0xc72d9c35506d8d9ffd11c05516d04cf95c3 else 0))) else (if j < 596 then (if j = 595 then 0xc72c4c055c6f8f9ffce9c4d6465083f11aa else 0) else (if j < 598 then (if j = 596 then 0xc56cdc095c728d8ffcffc6d4e6849ae3dc9 else 0) else (if j = 598 then 0xce6fbc912c648d6ffd48d1d406f083f3d66 else 0)))) else (if j < 644 then (if j < 642 then (if j = 641 then 0x404f41e0b1bbd5a9dbff2b9aef1dbf82a2a else 0) else (if j < 643 then (if j = 642 then 0x420ec274b5b714b9bbff261aaed5ac84e5f else 0) else (if j = 643 then 0x430f224cb5b415c9cfff26dbef15cb86e13 else 0))) else (if j < 708 then (if j < 707 then (if j = 644 then 0x450ec2d4bbaed509a7ff221bdec5bd88642 else 0) else (if j = 707 then 0x43cdb108e7bc97296bff2d98cf4d9186657 else 0)) else (if j < 709 then (if j = 708 then 0x488c21acd6b21699bfff219adf5dc190e09 else 0) else (if j = 709 then 0x470be0d8c6b898d9ebff2a5a5f2d9b90223 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 544 then (if j < 371 then (if j < 362 then (if j < 345 then (if j < 340 then (if j = 338 then 0x8000164256a2d8d9d98366e9494924bd962 else 0) else (if j < 343 then (if j = 340 then 0x800016fe809995d9b9866669793d33b8969 else 0) else (if j = 343 then 0x800015c6889d5599fdaf652a393d33bbd56 else 0))) else (if j < 360 then (if j = 345 then 0x8000160ea49e94eab15766e9f96517c0d4e else 0) else (if j < 361 then (if j = 360 then 0x803ff74738595a2bc0f29016c7756c7f303 else 0) else (if j = 361 then 0x803ff842f050d9eb2d4889d747658d7631d else 0)))) else (if j < 366 then (if j < 363 then (if j = 362 then 0x803ff6e6e0651fdb29008c18873d5180b1b else 0) else (if j < 365 then (if j = 363 then 0x803ff57f185e1f6c6cf194d7f7893b7fb07 else 0) else (if j = 365 then 0x803ff76ec6589cfb215d911757c55883ae7 else 0))) else (if j < 368 then (if j < 367 then (if j = 366 then 0x803ff72f0d485d8c39138d5797757071f32 else 0) else (if j = 367 then 0x803ff8f2aa481feb052f87d787b95d81b0e else 0)) else (if j < 369 then (if j = 368 then 0x803ff64ecc4d5e2c397092d7c7b95c73f16 else 0) else (if j = 369 then 0x803ff82e75441eab4daa8c17b7e96c7730b else 0))))) else (if j < 477 then (if j < 471 then (if j < 376 then (if j = 371 then 0x803ff642626d23badd5d8d59b7712d83f0e else 0) else (if j < 440 then (if j = 376 then 0x803ff76aa355633b7d0f8e97b7d91d88b0b else 0) else (if j = 440 then 0x800016e8efa05e3b1e2b6563a93a0cd8c74 else 0))) else (if j < 474 then (if j < 472 then (if j = 471 then 0x8000161e648ed35aa5f956695861589da2e else 0) else (if j = 472 then 0x8000166e0885546c75e55368880d3aa6255 else 0)) else (if j < 475 then (if j = 474 then 0x8000160e4290d3dba5cf5429185d40a4638 else 0) else (if j = 475 then 0x800015463e86167ba2095669280d37a3e4c else 0)))) else (if j < 533 then (if j < 531 then (if j = 477 then 0x803c5ffcf78a9457e1a9f99aa56a4f3a9dc else 0) else (if j < 532 then (if j = 531 then 0x803b41da01dcabc8953a7fde6cafff2ac50 else 0) else (if j = 532 then 0x803ac3256add2e078997805ecc83ff2a051 else 0))) else (if j < 535 then (if j < 534 then (if j = 533 then 0x803a61fda4dcec68918180de9c7fff2885c else 0) else (if j = 534 then 0x803a9329acd9aaa8057c7d1e7cdbff2a850 else 0)) else (if j < 536 then (if j = 535 then 0x803de3898ce7ab17217d799e2d87ff29839 else 0) else (if j = 536 then 0x803fc1c516f4f0f7b1ac7fdb8dbbff1c46e else 0)))))) else (if j < 569 then (if j < 551 then (if j < 548 then (if j < 546 then (if j = 544 then 0x803ae3811ade6fa84d80811e7c6bff22477 else 0) else (if j < 547 then (if j = 546 then 0x803ba44d4bde2d97ed577b9f0cdbff2645b else 0) else (if j = 547 then 0x803c14f910df6d2661ca7b1ead07ff29c46 else 0))) else (if j < 549 then (if j = 548 then 0x803c366c7be02da56e337b1f0cdbff29c47 else 0) else (if j < 550 then (if j = 549 then 0x803d03e8e4e8af36c5db7ddedce3ff27c47 else 0) else (if j = 550 then 0x803ba3d518e2ac3769cc7c9eacf3ff2844d else 0)))) else (if j < 564 then (if j < 553 then (if j = 551 then 0x803d65910ae3e9c6e1af759e6d9fff27846 else 0) else (if j < 563 then (if j = 553 then 0x803dc73451e56a75f22a765e8d83ff25c4a else 0) else (if j = 563 then 0x803ff981475ea0561b5153b1074924e6111 else 0))) else (if j < 566 then (if j < 565 then (if j = 564 then 0x803ff931d73ba215a7614fafd77531e7d15 else 0) else (if j = 565 then 0x803ff9a5d558dfd54f0a4ef007451ce6939 else 0)) else (if j < 568 then (if j = 566 then 0x803ff805d04fa186e71d50ef47693de8d0e else 0) else (if j = 568 then 0x803ff99a1b5cdd45bac54deec71135e893c else 0))))) else (if j < 765 then (if j < 574 then (if j < 570 then (if j = 569 then 0x803ffab9cc5b5935ff0350afd6e946e7d1b else 0) else (if j < 571 then (if j = 570 then 0x803ff901775fa5e4635154efc73905eb12e else 0) else (if j = 571 then 0x803ff975707160759efd552fc6f11ce992e else 0))) else (if j < 744 then (if j < 632 then (if j = 574 then 0x803ffa82304f9e044ef94f6d87111eea557 else 0) else (if j = 632 then 0x8000157e66b002292b0d80acb95cfcbb8f3 else 0)) else (if j < 758 then (if j = 744 then 0x800018d4f67d618427ba5d9d29265dc5d0b else 0) else (if j = 758 then 0x800018acfc849fc4cb935f5d993656c60fc else 0)))) else (if j < 777 then (if j < 766 then (if j = 765 then 0x80012a87371da667e54e69e837afff5f472 else 0) else (if j < 767 then (if j = 766 then 0x8000151a1a7961fda9345121d8be3fd74d1 else 0) else (if j = 767 then 0x8000159e0381a3cc992f53a1c8c24ecb0ea else 0))) else (if j < 781 then (if j < 779 then (if j = 777 then 0x8000166ef08421290d0f60278833c7658a3 else 0) else (if j = 779 then 0x8000153e288220cdbd074fa218d63bd50db else 0)) else (if j < 782 then (if j = 781 then 0x8000161df787e2dc51235321f8da4ccb0e6 else 0) else (if j = 782 then 0x80001661e292a40b811c54e1e8fe57c0cf7 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 310 oHint uHint (310+k)) 0 16 := by
  exact threshold_segment 310 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 310 oHint uHint (310+k)) 16 16 := by
  exact threshold_segment 310 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 310 oHint uHint (310+k)) 32 16 := by
  exact threshold_segment 310 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 310 oHint uHint (310+k)) 48 16 := by
  exact threshold_segment 310 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 310 oHint uHint (310+k)) 64 16 := by
  exact threshold_segment 310 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 310 oHint uHint (310+k)) 80 16 := by
  exact threshold_segment 310 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 310 oHint uHint (310+k)) 96 16 := by
  exact threshold_segment 310 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 310 oHint uHint (310+k)) 112 16 := by
  exact threshold_segment 310 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 310 oHint uHint (310+k)) 128 16 := by
  exact threshold_segment 310 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 310 oHint uHint (310+k)) 144 16 := by
  exact threshold_segment 310 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 310 oHint uHint (310+k)) 160 16 := by
  exact threshold_segment 310 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 310 oHint uHint (310+k)) 176 16 := by
  exact threshold_segment 310 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 310 oHint uHint (310+k)) 192 16 := by
  exact threshold_segment 310 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 310 oHint uHint (310+k)) 208 16 := by
  exact threshold_segment 310 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 310 oHint uHint (310+k)) 224 16 := by
  exact threshold_segment 310 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 310 oHint uHint (310+k)) 240 16 := by
  exact threshold_segment 310 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 310 oHint uHint (310+k)) 256 16 := by
  exact threshold_segment 310 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 310 oHint uHint (310+k)) 272 16 := by
  exact threshold_segment 310 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 310 oHint uHint (310+k)) 288 16 := by
  exact threshold_segment 310 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 310 oHint uHint (310+k)) 304 16 := by
  exact threshold_segment 310 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 310 oHint uHint (310+k)) 320 16 := by
  exact threshold_segment 310 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 310 oHint uHint (310+k)) 336 16 := by
  exact threshold_segment 310 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 310 oHint uHint (310+k)) 352 16 := by
  exact threshold_segment 310 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 310 oHint uHint (310+k)) 368 16 := by
  exact threshold_segment 310 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 310 oHint uHint (310+k)) 384 16 := by
  exact threshold_segment 310 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 310 oHint uHint (310+k)) 400 16 := by
  exact threshold_segment 310 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 310 oHint uHint (310+k)) 416 16 := by
  exact threshold_segment 310 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 310 oHint uHint (310+k)) 432 16 := by
  exact threshold_segment 310 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 310 oHint uHint (310+k)) 448 16 := by
  exact threshold_segment 310 oHint uHint 448 16 (by decide) (by decide) (by decide +kernel)


private theorem pass464 :
    segment (fun k => checkPair 310 oHint uHint (310+k)) 464 9 := by
  exact threshold_segment 310 oHint uHint 464 9 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 310 311 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224)))) (append_segment (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336))) (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 pass400)) (append_segment (append_segment pass416 pass432) (append_segment pass448 pass464)))))

end Row310

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
