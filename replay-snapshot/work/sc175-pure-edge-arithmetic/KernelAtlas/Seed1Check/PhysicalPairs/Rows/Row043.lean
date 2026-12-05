import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row043

private def oHint (j : Nat) : Nat := (if j < 474 then (if j < 467 then (if j < 387 then (if j < 385 then (if j = 384 then 0xa7ca3943320064334760457707b0446f773 else 0) else (if j < 386 then (if j = 385 then 0xac4a3987450062f32b57463907686362f75 else 0) else (if j = 386 then 0xad4c28f334006144ab494e7887785963b61 else 0))) else (if j < 388 then (if j = 387 then 0xb58ae9ab33005f3493414d7cb70c495bb6b else 0) else (if j < 466 then (if j = 388 then 0xac88c88b6e006163f75442f877b8545d79d else 0) else (if j = 466 then 0xb6cc698b1e0063732f7350b9d6f83567f75 else 0)))) else (if j < 470 then (if j < 468 then (if j = 467 then 0xb54a98e760006392e76d48f877344c5dfac else 0) else (if j < 469 then (if j = 468 then 0xbc89096b49006232cf7d473c46e01d5e7b7 else 0) else (if j = 469 then 0xbf4ae993510060534f664d7d36a84b52b9f else 0))) else (if j < 472 then (if j < 471 then (if j = 470 then 0xb70e18df3e0061544f5955b91704635af72 else 0) else (if j = 471 then 0xbf4f097717005f150f4d5c3cb6a43d5b75a else 0)) else (if j < 473 then (if j = 472 then 0xbac868a792005eb3eb5444bca72061477c4 else 0) else (if j = 473 then 0xb70af87b4a0061e3eb754c7987342662ba0 else 0))))) else (if j < 611 then (if j < 507 then (if j < 475 then (if j = 474 then 0xc64b696746005da4af4e51ffd680274eb9e else 0) else (if j < 476 then (if j = 475 then 0xc18e289736005ff4c36c583c06b42959f8a else 0) else (if j = 476 then 0xc84c18e7550061132390517d36681b543c9 else 0))) else (if j < 609 then (if j < 608 then (if j = 507 then 0xd7ddab8949ffc4128affd656ee78680befa else 0) else (if j = 608 then 0x68adc574e892fff821776e647c928b2ad94 else 0)) else (if j < 610 then (if j = 609 then 0x696dc58cbd947ff8a9746ca61c3a8c275a1 else 0) else (if j = 610 then 0x64ae25d4fb9b7ff7b5436fe2ccf69b2b57d else 0)))) else (if j < 614 then (if j < 612 then (if j = 611 then 0x68ee5580f1953ff845586fa4ac9a9226592 else 0) else (if j < 613 then (if j = 612 then 0x69ede5850a8ffff7c9716ee49cce772a996 else 0) else (if j = 613 then 0x636e1615189e7ff7252c6ca32d5e802d57e else 0))) else (if j < 616 then (if j < 615 then (if j = 614 then 0x65aea5e5139fbff7891f6ce48d1a832798a else 0) else (if j = 615 then 0x626f25f4fea93ff79d066ae43d1ea224d80 else 0)) else (if j < 617 then (if j = 616 then 0x666e55c0ec9c3ff8094168e5acb6872799c else 0) else (if j = 617 then 0x61ede61cc59c7ff7fd536be41caea02b982 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 569 then (if j < 241 then (if j < 166 then (if j < 103 then (if j < 101 then (if j = 99 then 0x800018b1fbae9f441a2b879f1962676e17d else 0) else (if j < 102 then (if j = 101 then 0x8000187a20a31d2482478760191a4f71988 else 0) else (if j = 102 then 0x8000188dd8a25b35467c851f290e3f741a8 else 0))) else (if j < 136 then (if j < 104 then (if j = 103 then 0x8000196df1a79c34c6288a9f991e516e190 else 0) else (if j = 104 then 0x8000191625aa6563ed9f8a61e9c2336757b else 0)) else (if j < 140 then (if j = 136 then 0x800019692748a9589e9fa011349eb59ca21 else 0) else (if j = 140 then 0x80001976947bd57a014599a4a6463c84979 else 0)))) else (if j < 187 then (if j < 172 then (if j = 166 then 0x803fffb1823d24040a5a4e5b4b323abe915 else 0) else (if j < 186 then (if j = 172 then 0x80001df60f0fac638685985596f6168666c else 0) else (if j = 186 then 0x80001931cb5e25279a3692d5764a7184257 else 0))) else (if j < 191 then (if j < 189 then (if j = 187 then 0x800019a16a68a2f84a47915776025385a65 else 0) else (if j = 189 then 0x80001a4d1c4aa8b89275a250d4aaa3a0220 else 0)) else (if j < 238 then (if j = 191 then 0x80001919085ead886e429d91a4bea1a5211 else 0) else (if j = 238 then 0x803ff9cb25815c00da6c68499a11bde05fc else 0))))) else (if j < 358 then (if j < 286 then (if j < 250 then (if j = 241 then 0x803ff7eedd65e1b332a665ca3a29ded71fd else 0) else (if j < 265 then (if j = 250 then 0x803ffe9d7546a874ba144c597b5e4db8135 else 0) else (if j = 265 then 0x803ff50f388b28d31a036948fa75d9d39fa else 0))) else (if j < 349 then (if j < 289 then (if j = 286 then 0x8000183a656f61957e578aa4b4f64968268 else 0) else (if j = 289 then 0x80001872586c9dc69a5788246562226e668 else 0)) else (if j < 352 then (if j = 349 then 0x801224fa7a8a4f0ffd2e61dfa92166b3206 else 0) else (if j = 352 then 0x800ff496788653fffd09605f890d61b5e08 else 0)))) else (if j < 513 then (if j < 440 then (if j = 358 then 0x800394129578916ffd6d4fa0191919d061b else 0) else (if j < 442 then (if j = 440 then 0x803ff6e0c1c49f9a21ee6e66586f1728a12 else 0) else (if j = 442 then 0x80001496607e0daea6014d5fb8e91bd661c else 0))) else (if j < 562 then (if j < 514 then (if j = 513 then 0x800017666e5fcdda56c38ea0f47f4d5460d else 0) else (if j = 514 then 0x800017926c630dd98ede8ea0f4874356e0a else 0)) else (if j < 567 then (if j = 562 then 0x80363ffdbb75d39649a3e41b363a5f57970 else 0) else (if j = 567 then 0x8035effdca8092462d84e09ac62a6f5657d else 0)))))) else (if j < 668 then (if j < 661 then (if j < 585 then (if j < 573 then (if j = 569 then 0x80369ffd9f8512a6b177e7da060a7755d6f else 0) else (if j < 584 then (if j = 573 then 0x80379ffdbf8ad575c14ee91a1616585b56e else 0) else (if j = 584 then 0x8008253a4f87058ffdea7f5f25d2db70212 else 0))) else (if j < 594 then (if j < 589 then (if j = 585 then 0x800014de5f7b00dfc279849f149b4f60e1c else 0) else (if j = 589 then 0x800015d2407cc3cdfe95859f64ab4161e18 else 0)) else (if j < 598 then (if j = 594 then 0x8000167251650fcb22b68c2064874c5561a else 0) else (if j = 598 then 0x8000176a5a5991a96eec90a0947b4e5360e else 0)))) else (if j < 664 then (if j < 662 then (if j = 661 then 0x80001889c795a6550e198f1ee9ba7a6954c else 0) else (if j < 663 then (if j = 662 then 0x80001995b69ea16569fa8f9e69ca676915e else 0) else (if j = 663 then 0x800018c9b198e105ba3d905e69b26668d66 else 0))) else (if j < 666 then (if j < 665 then (if j = 664 then 0x8000194dd695a4554dea8f1ee9a6716a553 else 0) else (if j = 665 then 0x80001991ffa0a3952d9688df29ea686d153 else 0)) else (if j < 667 then (if j = 666 then 0x80001936069ca0e571d1899f69c25d6ed59 else 0) else (if j = 667 then 0x800019622a98e4d4c19d88e019c25f7014a else 0))))) else (if j < 680 then (if j < 674 then (if j < 669 then (if j = 668 then 0x8000188e2097a62555a8862029de606f552 else 0) else (if j < 672 then (if j = 669 then 0x800018b5bfa1a3e472358f5ea9f66b69d4b else 0) else (if j = 672 then 0x8038505fff35d8f9831a74e986b9794bb4a else 0))) else (if j < 676 then (if j < 675 then (if j = 674 then 0x8038c007c953d9490b0873e876a96c51b53 else 0) else (if j = 675 then 0x8037d007ba559a48ff04746936996b4ff50 else 0)) else (if j < 677 then (if j = 676 then 0x8036d0078e61d7698b07756786b18d51b39 else 0) else (if j = 677 then 0x803cb007df485779133b6e67c665684c79d else 0)))) else (if j < 687 then (if j < 683 then (if j < 682 then (if j = 680 then 0x803ff1775853d6b81b8666a666255b4d7e8 else 0) else (if j = 682 then 0x803670072e7ed908f701742716997e56340 else 0)) else (if j < 685 then (if j = 683 then 0x80397007278496b8ab28706636817556b6b else 0) else (if j = 685 then 0x803b10070d80d6d8c74b6da6764d7450795 else 0))) else (if j < 715 then (if j < 710 then (if j = 687 then 0x80382006b0a01798a72670e5e6857859759 else 0) else (if j = 710 then 0x803ffb79d771993442e2ccd9778d7d7cde3 else 0)) else (if j < 762 then (if j = 715 then 0x803ff1961eac93e737be63a4761d54567ec else 0) else (if j = 762 then 0x803dc3ce9a9162973a34849f55b7ff1da1e else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 43 oHint uHint (43+k)) 736 4 := by
  decide +kernel


theorem checked : Rows 43 44 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352))))) (append_segment (append_segment (append_segment (append_segment pass368 (append_segment pass384 pass400)) (append_segment pass416 (append_segment pass432 pass448))) (append_segment (append_segment pass464 (append_segment pass480 pass496)) (append_segment pass512 (append_segment pass528 pass544)))) (append_segment (append_segment (append_segment pass560 (append_segment pass576 pass592)) (append_segment pass608 (append_segment pass624 pass640))) (append_segment (append_segment pass656 (append_segment pass672 pass688)) (append_segment pass704 (append_segment pass720 pass736))))))

end Row043

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
