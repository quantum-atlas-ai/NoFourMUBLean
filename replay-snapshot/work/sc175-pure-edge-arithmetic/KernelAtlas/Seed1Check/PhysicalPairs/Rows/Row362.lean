import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row362

private def oHint (j : Nat) : Nat := (if j < 570 then (if j < 549 then (if j < 543 then (if j < 534 then (if j < 532 then (if j = 531 then 0x71be541097f83ff40d7824da5f37e07fc02 else 0) else (if j < 533 then (if j = 532 then 0x717c153056f6bd235dd0239e1e8bce81401 else 0) else (if j = 533 then 0x6d7d448c3ef97e742dba2bdb2f0bd67ac01 else 0))) else (if j < 535 then (if j = 534 then 0x6d3b255066edfbf43db4279f9e5fa185c01 else 0) else (if j < 536 then (if j = 535 then 0x6839964848e87bf409bb27219e736d89c01 else 0) else (if j = 536 then 0x713d93f0eafff8e469691b5b2f77de7543c else 0)))) else (if j < 546 then (if j < 544 then (if j = 543 then 0x6dfa56101ef3f8d3be0425219ddfbe80401 else 0) else (if j < 545 then (if j = 544 then 0x6f7ca50033fffbd3d5cf205d6eb7f57481a else 0) else (if j = 545 then 0x6db796e401ecb783862b2fe1cd578d81c20 else 0))) else (if j < 547 then (if j = 546 then 0x6a3bd5c83ef9bb63d1b619613ebbc37e801 else 0) else (if j < 548 then (if j = 547 then 0x69b8270826e6f91399fb29239dbb6f8a401 else 0) else (if j = 548 then 0x67f2e8a401d433441a3f3ee4fc771b8b437 else 0))))) else (if j < 563 then (if j < 552 then (if j < 550 then (if j = 549 then 0x69f7c6fc01e9b993b2092fe0ddef6e82425 else 0) else (if j < 551 then (if j = 550 then 0x6777e6d401e6b9145dfb32e15de76784814 else 0) else (if j = 551 then 0x6236f79c04e3374471ef2a658dc3448bc01 else 0))) else (if j < 553 then (if j = 552 then 0x66b5080001de73c44e2b32a62ccf478a816 else 0) else (if j < 562 then (if j = 553 then 0x63f0793c01caafc5223845261c26e68c055 else 0) else (if j = 562 then 0xb6d3dffe433c07cad996a68de549e0dadd3 else 0)))) else (if j < 566 then (if j < 564 then (if j = 563 then 0xb4d36ffdf738ca3b01bfaa4ec4f9bce15d7 else 0) else (if j < 565 then (if j = 564 then 0xb7940ffe1d2f0c6ac9aaa38cf57dd6e0dd6 else 0) else (if j = 565 then 0xb393affe1b3f0bda3999a34e7549c9dd9e5 else 0))) else (if j < 568 then (if j < 567 then (if j = 566 then 0xb414cffdee3a8c3a55ca9c8fb545c8e1ddf else 0) else (if j = 567 then 0xb2952ffe4e4c470a1d839c0f7585f4d3ddd else 0)) else (if j < 569 then (if j = 568 then 0xb214fffe12498b79b1a099903555d3dadee else 0) else (if j = 569 then 0xb3153ffe174747da5db29f104531d9d9de0 else 0)))))) else (if j < 692 then (if j < 634 then (if j < 573 then (if j < 571 then (if j = 570 then 0xba136ffe1d360d1a9d90ae8ba519bbe09f3 else 0) else (if j < 572 then (if j = 571 then 0xb413fffdfc460a2a4db3a68fe4d1b7dddf1 else 0) else (if j = 572 then 0xbc150ffe2b3c889afd96ac8c1515d9dd9e4 else 0))) else (if j < 574 then (if j = 573 then 0xb5940ffe404c094a0d75a88e250dcfd79f5 else 0) else (if j < 633 then (if j = 574 then 0xb8d4dffe41428b69e97fa00ce565e4db9f0 else 0) else (if j = 633 then 0x2b11c669cc9c4806d3e5ffd9fb904535672 else 0)))) else (if j < 689 then (if j < 635 then (if j = 634 then 0x295026fe058c47763bf5ffda7b743a3b266 else 0) else (if j < 688 then (if j = 635 then 0x38cf568a1e81cbc693caffd95a9c484028e else 0) else (if j = 688 then 0x490f778e3474cc46f38affd6d9e4824aa7d else 0))) else (if j < 690 then (if j = 689 then 0x3a910759f090c7a73ba1ffd82ab4803ea65 else 0) else (if j < 691 then (if j = 690 then 0x3f904631d2a007c7abacffd63adc7b3c289 else 0) else (if j = 691 then 0x2f4e4649eca00546bbf0ffd80bb04935e84 else 0))))) else (if j < 698 then (if j < 695 then (if j < 693 then (if j = 692 then 0x448f771dc3aa43d7f386ffd57aaca738a81 else 0) else (if j < 694 then (if j = 693 then 0x4a4fb775fb894a278775ffd689ec9a43a82 else 0) else (if j = 694 then 0x548ec77e057e4d374f73ffd4c994984ba97 else 0))) else (if j < 696 then (if j = 695 then 0x5acf4749cc9649a82b58ffd2b994c249696 else 0) else (if j < 697 then (if j = 696 then 0x444da665ee9789171fb6ffd5daa86e3f69e else 0) else (if j = 697 then 0x39ce6755dc9b46a6fbabffd86ac07435e8d else 0)))) else (if j < 701 then (if j < 699 then (if j = 698 then 0x4c8e17de33738c071b76ffd749988d45e93 else 0) else (if j < 700 then (if j = 699 then 0x4dcd5729a89b4b174395ffd56a08843f2b5 else 0) else (if j = 700 then 0x5bcec8c5b287cb979f55ffd3c944c549695 else 0))) else (if j < 703 then (if j < 702 then (if j = 701 then 0x5e4df91d887e5026df76ffd379209e4daba else 0) else (if j = 702 then 0x55ccd76595a588675f93ffd2ca10a041eb5 else 0)) else (if j < 705 then (if j = 703 then 0x5f0e57bd3dad4a081f6effd1598cc4446bd else 0) else (if j = 705 then 0x5dcd799503a989a74b7cffd23970c641ebe else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 508 then (if j < 460 then (if j < 440 then (if j < 421 then (if j = 420 then 0x803f28a5487eb1b0077442ae765354930d8 else 0) else (if j = 421 then 0x803ff79d91719f03b7e746b0764f4192cbe else 0)) else (if j < 458 then (if j = 440 then 0x803ff590ae996c9856af646de70aec7e4e2 else 0) else (if j < 459 then (if j = 458 then 0x803ff9010773f715aa155c735a64f993d6f else 0) else (if j = 459 then 0x803ff745758970953a4363f19aa50c9015e else 0)))) else (if j < 463 then (if j < 461 then (if j = 460 then 0x803ff60d5884af05deb163b27ab11488568 else 0) else (if j < 462 then (if j = 461 then 0x803ff7fd1c8ab0d546636433ba51068c963 else 0) else (if j = 462 then 0x803ff719447c3425ae5f56f1cb111494958 else 0))) else (if j < 464 then (if j = 463 then 0x803ff6dd4e94ad857a795ab24af92b90546 else 0) else (if j < 465 then (if j = 464 then 0x803ff7213771f4c5c28260f28a98fd8d177 else 0) else (if j = 465 then 0x803ff6c1097f72460ea758331ae91b8d55f else 0))))) else (if j < 640 then (if j < 521 then (if j < 509 then (if j = 508 then 0x803ff7b125806f66766258f36aad1c8ed5e else 0) else (if j < 510 then (if j = 509 then 0x803ff79cdd6a7437029456f40a9d0f8bd76 else 0) else (if j = 510 then 0x803ff748cf84ae670ea960b439dd1585195 else 0))) else (if j < 527 then (if j = 521 then 0x8000154a366ca98ba545739be72280ab178 else 0) else (if j < 639 then (if j = 527 then 0x800016e5cf6ce94aed7472dc372e78aad7b else 0) else (if j = 639 then 0x800015a1b786a1d95256416e7a81e998528 else 0)))) else (if j < 710 then (if j < 685 then (if j = 640 then 0x80001681909319c9e6743eae6a89df99934 else 0) else (if j < 687 then (if j = 685 then 0x80001d486da2e724ce14ccd708d9f45a5c9 else 0) else (if j = 687 then 0x80001bc4b8a8a6453a04c6d7b8f5f65cdc3 else 0))) else (if j < 719 then (if j = 710 then 0x800014a1cba1db269f2b2fb15a9a0095d31 else 0) else (if j < 750 then (if j = 719 then 0x80077ffc7e886613a220d0990891dc5d5be else 0) else (if j = 750 then 0x800ebffcf94c6685222563683936257bd92 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 362 oHint uHint (362+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 362 oHint uHint (362+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 362 oHint uHint (362+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 362 oHint uHint (362+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 362 oHint uHint (362+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 362 oHint uHint (362+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 362 oHint uHint (362+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 362 oHint uHint (362+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 362 oHint uHint (362+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 362 oHint uHint (362+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 362 oHint uHint (362+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 362 oHint uHint (362+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 362 oHint uHint (362+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 362 oHint uHint (362+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 362 oHint uHint (362+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 362 oHint uHint (362+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 362 oHint uHint (362+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 362 oHint uHint (362+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 362 oHint uHint (362+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 362 oHint uHint (362+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 362 oHint uHint (362+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 362 oHint uHint (362+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 362 oHint uHint (362+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 362 oHint uHint (362+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 362 oHint uHint (362+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 362 oHint uHint (362+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 362 oHint uHint (362+k)) 416 5 := by
  decide +kernel


theorem checked : Rows 362 363 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)))) (append_segment (append_segment (append_segment pass208 (append_segment pass224 pass240)) (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304))) (append_segment (append_segment pass320 (append_segment pass336 pass352)) (append_segment (append_segment pass368 pass384) (append_segment pass400 pass416)))))

end Row362

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
