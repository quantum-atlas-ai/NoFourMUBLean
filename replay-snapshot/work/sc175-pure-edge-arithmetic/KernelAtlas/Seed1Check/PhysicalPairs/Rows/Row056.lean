import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row056

private def oHint (j : Nat) : Nat := (if j < 473 then (if j < 388 then (if j < 384 then (if j < 108 then (if j < 107 then (if j = 105 then 0x44f1623758023ff825fe147a5b4476bd5b0 else 0) else (if j = 107 then 0x49efd2e357007e37562a18f97aa0c5af5c0 else 0)) else (if j < 111 then (if j = 108 then 0x47b19167b00c7ff66a1b157b6a70c9b15af else 0) else (if j = 111 then 0x3c6f81cfff01ff5615f1157ccba450c8166 else 0))) else (if j < 386 then (if j < 385 then (if j = 384 then 0xa38bc8df4b0525538b2e3db31938017cf7a else 0) else (if j = 385 then 0xa94b292f690064534b2f3ab5b918027178e else 0)) else (if j < 387 then (if j = 386 then 0xaaccd89f5400e284cb2343b529000171f7a else 0) else (if j = 387 then 0xaf0c39135107a084af1340b7d8dc016b77d else 0)))) else (if j < 469 then (if j < 467 then (if j < 466 then (if j = 388 then 0xa88a182b8803e2b443213834b960016c7ad else 0) else (if j = 466 then 0xaf4e38ff310a6443933a47b4b8a00176f76 else 0)) else (if j < 468 then (if j = 467 then 0xafccc8876806e4a3773241b408dc016ebaa else 0) else (if j = 468 then 0xb0cc68b34e11a303832b407558bc016fb9f else 0))) else (if j < 471 then (if j < 470 then (if j = 469 then 0xb70cc8f76709a193ab2e4137d8980164ba8 else 0) else (if j = 470 then 0xb48ed88b5900629487344ab5b89c016a78c else 0)) else (if j < 472 then (if j = 471 then 0xb71018db2c0aa0452f1e4f37686c016bb67 else 0) else (if j = 472 then 0xb5499827b30520042b2035b8691001587df else 0))))) else (if j < 611 then (if j < 507 then (if j < 475 then (if j < 474 then (if j = 473 then 0xaecd27ff550d22c45f3144f3f8cc0172397 else 0) else (if j = 474 then 0xb98d989754111f14fb0d457898880161f9a else 0)) else (if j < 476 then (if j = 475 then 0xb7cfb80b420e60f50f2c4db6086c016ab88 else 0) else (if j = 476 then 0xbacef8475211e213db3a4935e8500167bb0 else 0))) else (if j < 609 then (if j < 608 then (if j = 507 then 0xcee06a5d7bfa45a2e2fdc7dadec8011eef5 else 0) else (if j = 608 then 0x67edb580df933ff8557160264d961c359aa else 0)) else (if j < 610 then (if j = 609 then 0x65ed25fcaf92bff8d1645ee6ed6e1437dac else 0) else (if j = 610 then 0x62ae45f0ef9e3ff7e1336064de2a2b34990 else 0)))) else (if j < 615 then (if j < 613 then (if j < 612 then (if j = 611 then 0x65ae35c8e595bff8714660a62dde1a335a1 else 0) else (if j = 612 then 0x67edd5ad0090fff7f56361a61dda0d355a7 else 0)) else (if j < 614 then (if j = 613 then 0x606e46490da27ff749115e64ce821a3618f else 0) else (if j = 614 then 0x612ea64d08a2fff7a4fc5e25be6e1233d95 else 0))) else (if j < 617 then (if j < 616 then (if j = 615 then 0x5e2f3654f3acfff7b8e65a65ce86293118f else 0) else (if j = 616 then 0x642e2600e29cfff8312e5a270dda1434daf else 0)) else (if j < 618 then (if j = 617 then 0x602d8668c09afff7f94c5d259dc62d38598 else 0) else (if j = 618 then 0x52f0570527b8be15710352e55ffe252a979 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 442 then (if j < 286 then (if j < 146 then (if j < 104 then (if j < 102 then (if j < 101 then (if j = 99 then 0x80001889fca6a004c6147f646a91ad7a97d else 0) else (if j = 101 then 0x80001856239a1dd52a357f650a359a7e989 else 0)) else (if j < 103 then (if j = 102 then 0x8000186dd7991bb6026b7c641a2d8781dac else 0) else (if j = 103 then 0x80001949f09e1d057a1782a4aa49967b193 else 0))) else (if j < 140 then (if j < 136 then (if j = 104 then 0x8000191620a56584898d88e2b9d6056b18c else 0) else (if j = 136 then 0x8000192d4c552788ae7394998662099b204 else 0)) else (if j < 144 then (if j = 140 then 0x8000195e8080d639a55894a6f7bdb98cd63 else 0) else (if j = 144 then 0x800019ca3981547925c396a53861a791d4a else 0)))) else (if j < 191 then (if j < 172 then (if j < 166 then (if j = 146 then 0x8000197e388cd5e8bdac94a55891a08fd53 else 0) else (if j = 166 then 0x803f5ffd2d3c25d4567449e22ce192b5911 else 0)) else (if j < 189 then (if j = 172 then 0x80001e1e0c176a33e26c96daf735b98b64f else 0) else (if j = 189 then 0x80001a0541562708aa4d9759165dfc9de04 else 0))) else (if j < 241 then (if j < 238 then (if j = 191 then 0x800018f12f682b9872209419a66a01a29f0 else 0) else (if j = 238 then 0x803ffa02f77da111123e7c0ce905d4df9aa else 0)) else (if j < 250 then (if j = 241 then 0x803ff85ab56765c3366d784dd93dead7da7 else 0) else (if j < 265 then (if j = 250 then 0x803ffef11d446a94f63245e0bd2d9eb092c else 0) else (if j = 265 then 0x803ff62f0188ea231de57a4d29b5ced6da5 else 0)))))) else (if j < 353 then (if j < 349 then (if j < 307 then (if j < 289 then (if j = 286 then 0x8000185a6a6f6036063f7ce7c6918080666 else 0) else (if j = 289 then 0x800018965e6b5c770e447ae756dd6185e69 else 0)) else (if j < 348 then (if j = 307 then 0x800ed49a82940baffd4d616229c51fb91e7 else 0) else (if j = 348 then 0x801274d67e8f4b8ffd5764a1696944b35f0 else 0))) else (if j < 351 then (if j < 350 then (if j = 349 then 0x801174ba818b8e1ffd3f62e1194d42b6df3 else 0) else (if j = 350 then 0x800bd456a68c103ffd0f5ca229b50bc09f0 else 0)) else (if j < 352 then (if j = 351 then 0x8006f442b18592fffcf557a2f9c8e9c8df1 else 0) else (if j = 352 then 0x800f144e808812fffd1c6121494d31bb5f3 else 0)))) else (if j < 358 then (if j < 355 then (if j < 354 then (if j = 353 then 0x80001382ae85945fad2651640a04add55ef else 0) else (if j = 354 then 0x8007f41a9e8451fffd2a56a1c988f2ce9f7 else 0)) else (if j < 357 then (if j = 355 then 0x800303c68587120ffd4d532289b4cbd69f0 else 0) else (if j = 357 then 0x8000147e818050ee89ad50a38998c3d89f2 else 0))) else (if j < 374 then (if j < 359 then (if j = 358 then 0x8002b3aea27b90affd7a5062c980cad9dfa else 0) else (if j = 359 then 0x800013fa7380923e41d850a2b9acb6db5fd else 0)) else (if j < 440 then (if j = 374 then 0x800014368978d3ada1e251a3a97cbed6dfe else 0) else (if j < 441 then (if j = 440 then 0x803ff784d3c0dfc9c5db52a69932b23fa4c else 0) else (if j = 441 then 0x80001496697e0f3e69ec4ee26988c0de9fc else 0))))))) else (if j < 672 then (if j < 662 then (if j < 455 then (if j < 451 then (if j < 450 then (if j = 442 then 0x800014526b808e4e79fd50230974c0de5f2 else 0) else (if j = 450 then 0x8000156a6a758f6d322350a2e948d4d99ff else 0)) else (if j < 454 then (if j = 451 then 0x800015664480128bde4456233958ddcee01 else 0) else (if j = 454 then 0x800015e66c77519b2a5a55640930e5cd200 else 0))) else (if j < 660 then (if j < 659 then (if j = 455 then 0x800016125077907b5e7155a34918ebcee06 else 0) else (if j = 659 then 0x80001899df97a305d9f781a47ad5f371540 else 0)) else (if j < 661 then (if j = 660 then 0x8000187e228ee6856dc17fe4eaa9fb7652f else 0) else (if j = 661 then 0x80001855dc9a65d4ce1584647aee0070925 else 0)))) else (if j < 666 then (if j < 664 then (if j < 663 then (if j = 662 then 0x80001975cca4208525f384241b0de970d36 else 0) else (if j = 663 then 0x800018adc69ee0956a3185244afde77013c else 0)) else (if j < 665 then (if j = 664 then 0x80001925ed9aa38511e283a47addf67292d else 0) else (if j = 665 then 0x8000197216a52274fd907d246b15f175d2e else 0))) else (if j < 668 then (if j < 667 then (if j = 666 then 0x8000191e1da1e01539c47de4daf9e477931 else 0) else (if j = 667 then 0x80001942419da3d499947e24bac1fb78526 else 0)) else (if j < 669 then (if j = 668 then 0x80001862379be56529a07ba4baddfd76d30 else 0) else (if j < 670 then (if j = 669 then 0x80001891d3a76344263084e44b31f470921 else 0) else (if j = 670 then 0x800019221ea5e6533dce8522da96276e533 else 0)))))) else (if j < 681 then (if j < 676 then (if j < 674 then (if j < 673 then (if j = 672 then 0x8037607fff389a8986ec6b2ba834d263f2d else 0) else (if j = 673 then 0x8036d1d7ff2f5da8aec2682ab840bd6af3c else 0)) else (if j < 675 then (if j = 674 then 0x8037f007cf555ac926db69eae834bd69f35 else 0) else (if j = 675 then 0x80376007c6565b9912d969eb9828b868b38 else 0))) else (if j < 679 then (if j < 677 then (if j = 676 then 0x80367007986258d992e16be9e814ea68320 else 0) else (if j = 677 then 0x803b6007e74959493b0762eb08349b68777 else 0)) else (if j < 680 then (if j = 679 then 0x803a7007e4471a892f03632bb82c9666f76 else 0) else (if j = 680 then 0x803ff157695118883b61576af830596bfd4 else 0)))) else (if j < 686 then (if j < 683 then (if j < 682 then (if j = 681 then 0x803b30076b719a584f0d60ea9818836f782 else 0) else (if j = 682 then 0x80362007387f9a5902d96a698804d66db28 else 0)) else (if j < 685 then (if j = 683 then 0x8038c0072c865858befd65e9180cbf6fb4c else 0) else (if j = 685 then 0x803ab00712819878d7226169e804a46c37b else 0))) else (if j < 710 then (if j < 687 then (if j = 686 then 0x803a900686abd9f7db2c606967f4867637a else 0) else (if j = 687 then 0x8037f006b6a1d918a6fe66e897ecc97233f else 0)) else (if j < 715 then (if j = 710 then 0x803ffab5b7671eb492f5c35db930ee7b1ef else 0) else (if j < 762 then (if j = 715 then 0x803ff1ba09b195a7239e556887e46a74fd7 else 0) else (if j = 762 then 0x803ff452518ee2360abd6928e8570b19a42 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 56 oHint uHint (56+k)) 720 7 := by
  decide +kernel


theorem checked : Rows 56 57 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352))))) (append_segment (append_segment (append_segment (append_segment pass368 pass384) (append_segment pass400 (append_segment pass416 pass432))) (append_segment (append_segment pass448 (append_segment pass464 pass480)) (append_segment pass496 (append_segment pass512 pass528)))) (append_segment (append_segment (append_segment pass544 (append_segment pass560 pass576)) (append_segment pass592 (append_segment pass608 pass624))) (append_segment (append_segment pass640 (append_segment pass656 pass672)) (append_segment pass688 (append_segment pass704 pass720))))))

end Row056

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
