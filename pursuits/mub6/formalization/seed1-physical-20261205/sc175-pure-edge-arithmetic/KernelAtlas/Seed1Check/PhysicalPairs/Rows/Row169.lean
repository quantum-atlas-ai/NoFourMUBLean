import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row169

private def oHint (j : Nat) : Nat := (if j < 680 then (if j < 672 then (if j < 425 then (if j < 423 then (if j = 329 then 0x6198f8663776534ffcaff41f100e624c298 else 0) else (if j < 424 then (if j = 423 then 0xc5d4c85fff546fe2b4e96c6ba663633cda2 else 0) else (if j = 424 then 0xc59517ebff542fc2851668ecd653773c98d else 0))) else (if j < 445 then (if j < 443 then (if j = 425 then 0xc6d6a84fff502e7340f3642907436e3a9b3 else 0) else (if j = 443 then 0xcbdbbffdf15ca9b5c8878b97c867867d0c8 else 0)) else (if j < 447 then (if j = 445 then 0xca1b9ffe015ce7e550af90d84843677f4ca else 0) else (if j = 447 then 0xcb5ceffe06582995ec7b8b182873727c4d9 else 0)))) else (if j < 676 then (if j < 674 then (if j < 673 then (if j = 672 then 0x526faffcda55da9b0573e95801fdcdc397b else 0) else (if j = 673 then 0x51ae0f5cc064da2af188ffd8c0edcab05a6 else 0)) else (if j < 675 then (if j = 674 then 0x4b2fbffcee5ad8cb056afcd760d1d3bd993 else 0) else (if j = 675 then 0x4c2e4ffcbe5d5adb0170f1993141b6bf99c else 0))) else (if j < 678 then (if j < 677 then (if j = 676 then 0x502eaffcf64d9abae17fe51a21adddc2572 else 0) else (if j = 677 then 0x4fee6ffce05259fadd90ff59f095e4b2987 else 0)) else (if j < 679 then (if j = 678 then 0x546caffc83609c7a8da1ff9cb069d8a799d else 0) else (if j = 679 then 0x526cfffcae551c6ac196f01be135ceb458e else 0))))) else (if j < 713 then (if j < 684 then (if j < 682 then (if j < 681 then (if j = 680 then 0x556c0ffcd14c5c4a69aff7dd70adeea6d8c else 0) else (if j = 681 then 0x4d6c6fa0d55a9aeaad8fffdba045d3ac5a8 else 0)) else (if j < 683 then (if j = 682 then 0x4a6d4ffce0539afadd7bec9b4105c5be992 else 0) else (if j = 683 then 0x486e0ffd014f195b017effdaa009e1b818c else 0))) else (if j < 686 then (if j < 685 then (if j = 684 then 0x5d6a1ffca1509fa9ddbbe5a0316dee9f597 else 0) else (if j = 685 then 0x4f6c3ffcd7495c3acd9cef5d40ddd9b3d87 else 0)) else (if j < 687 then (if j = 686 then 0x482b3f94e6565b7ac982fa9d6005c7b01af else 0) else (if j = 687 then 0x462ceffcfb4b1a8b157af15d0031d4bf586 else 0)))) else (if j < 717 then (if j < 715 then (if j < 714 then (if j = 713 then 0x542a5ffcd04e5d7a0dacfb9f402de99e5a6 else 0) else (if j = 714 then 0x60a88ffcb649a1e96dbadfe18195f9981a1 else 0)) else (if j < 716 then (if j = 715 then 0x4f2b0f9901439bcad1a8f91f0005eda998e else 0) else (if j = 716 then 0x4fea8ffcca481d9a99a6f49eb069dcab197 else 0))) else (if j < 719 then (if j < 718 then (if j = 717 then 0x4da9af94de4e5dba9593f85fd005d2a59af else 0) else (if j = 718 then 0x55297ffcec3a5eea65b3f0a0b089eba0d99 else 0)) else (if j < 723 then (if j = 719 then 0x5328cd94fa655b3a99bef0221005fb9f59f else 0) else (if j = 723 then 0x52e8bfb4ea41a03a7193f5e1c005e49d1a9 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 495 then (if j < 215 then (if j < 205 then (if j < 199 then (if j < 197 then (if j = 196 then 0x8006e979a171a4372222fb1c10066c5867a else 0) else (if j < 198 then (if j = 197 then 0x800819019e71e816862bf8dc10067756e7f else 0) else (if j = 198 then 0x8005c915ca6ce746e204ff5ae0067553686 else 0))) else (if j < 201 then (if j < 200 then (if j = 199 then 0x800748d9ad67a6b74e36f79c80067a55680 else 0) else (if j = 200 then 0x8009c9517c68e7f6d64ff51c90067e58679 else 0)) else (if j < 204 then (if j = 201 then 0x80072985bd5b65273a4dfb5b80067754687 else 0) else (if j = 204 then 0x800939817d5ca4a7e26af25d90067959674 else 0)))) else (if j < 209 then (if j < 207 then (if j < 206 then (if j = 205 then 0x8007f9ed9467e3c74e39fbdbb0066e58a79 else 0) else (if j = 206 then 0x8005197d686e27a7b60ffbdb40067b58e74 else 0)) else (if j < 208 then (if j = 207 then 0x8007eac5fd5ae1b64e39d82cd006354767a else 0) else (if j = 208 then 0x80093b01f65aa2d5f636db6c0006354727a else 0))) else (if j < 211 then (if j < 210 then (if j = 209 then 0x80091b0e12669ed62a1ad8ed7006284a26f else 0) else (if j = 210 then 0x800a2b520b66e005ca14dbecc0062749a71 else 0)) else (if j < 212 then (if j = 211 then 0x80094b75d95f62266a13db2c70063548272 else 0) else (if j = 212 then 0x800a2b89ee6062161608df2bf0063047672 else 0))))) else (if j < 228 then (if j < 222 then (if j < 217 then (if j = 215 then 0x800257ee7e4be619e57fe266c006587e1b4 else 0) else (if j < 220 then (if j = 217 then 0x800317b64342284a89a4dea6f006697f1ae else 0) else (if j = 220 then 0x8003b802af4de6494963e3e73006557adb8 else 0))) else (if j < 224 then (if j < 223 then (if j = 222 then 0x8007975e893e699a2586dba87006677bdb1 else 0) else (if j = 223 then 0x8005b7fe7937a7ba6997df67a0065f7f9a7 else 0)) else (if j < 226 then (if j = 224 then 0x8000e8267041246a49ade4e68006597fda7 else 0) else (if j = 226 then 0x800557b6bd41a729b970e1280006567ddaa else 0)))) else (if j < 378 then (if j < 347 then (if j < 265 then (if j = 228 then 0x8002f7e28940e789c592e1677006657b9ab else 0) else (if j = 265 then 0x8000135b3a67aeb91d1da33034b9c98ad53 else 0)) else (if j < 360 then (if j = 347 then 0x802fd9e6aa5ad7297d93e36d7005e86062a else 0) else (if j = 360 then 0x8005a6b5b691e118a61ac4e190068c7167b else 0))) else (if j < 491 then (if j < 489 then (if j = 378 then 0x80019579259d2828626fc2dda006a374a9d else 0) else (if j = 489 then 0x800016e60bc653c805efb3d8b8a1725b297 else 0)) else (if j < 494 then (if j = 491 then 0x8000162633bbd9e72df3b3d93891705ce90 else 0) else (if j = 494 then 0x800015de05c117775639b599983d6d5b2a1 else 0)))))) else (if j < 549 then (if j < 538 then (if j < 529 then (if j < 499 then (if j = 495 then 0x8000149e3bcfd8070e22b3d918e15c5a69a else 0) else (if j < 510 then (if j = 499 then 0x80001561d3c5d488e643b49b07c96d5cea1 else 0) else (if j = 510 then 0x803ff5c56a73503bbf6a40ac863db46e342 else 0))) else (if j < 533 then (if j < 532 then (if j = 529 then 0x80011387679a25d858e680fff222935c96b else 0) else (if j = 532 then 0x800014b3698a22880d1afc9424ae8349de8 else 0)) else (if j < 537 then (if j = 533 then 0x800013cb95806049292cf395b4ee804e9d3 else 0) else (if j = 537 then 0x80055db51e851d756630ffccb6764b4363f else 0)))) else (if j < 542 then (if j < 540 then (if j < 539 then (if j = 538 then 0x80013d49037ca1855e48ffcc36525f3ea4d else 0) else (if j = 539 then 0x8002ed61048920b56e19ffcd66525a3fa3b else 0)) else (if j < 541 then (if j = 540 then 0x80028d353d8a9fb4f213ffcd164e5742639 else 0) else (if j = 541 then 0x80001cc0cf81e3460645f9cda65a633ce4e else 0))) else (if j < 546 then (if j < 544 then (if j = 542 then 0x80001c211987a4656a21f50e16566941a41 else 0) else (if j = 544 then 0x800015171083e4e8ad26dc54267a7b561d0 else 0)) else (if j < 547 then (if j = 546 then 0x8000960b7688e09838d0ffd374aa80475f5 else 0) else (if j = 547 then 0x8001265f1a8e20473d46ffd324aa7249602 else 0))))) else (if j < 671 then (if j < 554 then (if j < 550 then (if j = 549 then 0x8000154302986297295cf793e50e704b5f7 else 0) else (if j < 551 then (if j = 550 then 0x80001557248adee82567f69484f26f4ddee else 0) else (if j = 551 then 0x8002b763298ada87a943ffd344aa6849a09 else 0))) else (if j < 561 then (if j < 556 then (if j = 554 then 0x80012cd9248460959e23ffcc66525940e47 else 0) else (if j = 556 then 0x80001bdd027ea5261e34ef8e367e6941a4b else 0)) else (if j < 670 then (if j = 561 then 0x80001c6cfc88a1f63a19f98db6665c3fe46 else 0) else (if j = 670 then 0x80355b8a7e86de228600ffc9c775dd55252 else 0)))) else (if j < 744 then (if j < 742 then (if j < 741 then (if j = 671 then 0x80392ae29b6869d2a5c4ffc50919be5265d else 0) else (if j = 741 then 0x803f677542b6bff2696e3d952b1770751ae else 0)) else (if j < 743 then (if j = 742 then 0x803ff7ad06a1ff5305d04416aa4f986d9a3 else 0) else (if j = 743 then 0x803f581952b97ff358ed35959b6f6c745b8 else 0))) else (if j < 760 then (if j < 753 then (if j = 744 then 0x803fd8791ca93ff0a9f73554fb837c7759f else 0) else (if j = 753 then 0x803fd659bfb3bff6405048966a27816bdc0 else 0)) else (if j < 761 then (if j = 760 then 0x803ff549f39bbec838565ad7c8cfa7621bb else 0) else (if j = 761 then 0x803e75c625af3df7480150159a0f6f6bdcb else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 169 oHint uHint (169+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 169 oHint uHint (169+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 169 oHint uHint (169+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 169 oHint uHint (169+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 169 oHint uHint (169+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 169 oHint uHint (169+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 169 oHint uHint (169+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 169 oHint uHint (169+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 169 oHint uHint (169+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 169 oHint uHint (169+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 169 oHint uHint (169+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 169 oHint uHint (169+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 169 oHint uHint (169+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 169 oHint uHint (169+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 169 oHint uHint (169+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 169 oHint uHint (169+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 169 oHint uHint (169+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 169 oHint uHint (169+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 169 oHint uHint (169+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 169 oHint uHint (169+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 169 oHint uHint (169+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 169 oHint uHint (169+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 169 oHint uHint (169+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 169 oHint uHint (169+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 169 oHint uHint (169+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 169 oHint uHint (169+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 169 oHint uHint (169+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 169 oHint uHint (169+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 169 oHint uHint (169+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 169 oHint uHint (169+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 169 oHint uHint (169+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 169 oHint uHint (169+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 169 oHint uHint (169+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 169 oHint uHint (169+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 169 oHint uHint (169+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 169 oHint uHint (169+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 169 oHint uHint (169+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 169 oHint uHint (169+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 169 oHint uHint (169+k)) 608 6 := by
  decide +kernel


theorem checked : Rows 169 170 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288))))) (append_segment (append_segment (append_segment (append_segment pass304 pass320) (append_segment pass336 (append_segment pass352 pass368))) (append_segment (append_segment pass384 pass400) (append_segment pass416 (append_segment pass432 pass448)))) (append_segment (append_segment (append_segment pass464 pass480) (append_segment pass496 (append_segment pass512 pass528))) (append_segment (append_segment pass544 pass560) (append_segment pass576 (append_segment pass592 pass608))))))

end Row169

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
