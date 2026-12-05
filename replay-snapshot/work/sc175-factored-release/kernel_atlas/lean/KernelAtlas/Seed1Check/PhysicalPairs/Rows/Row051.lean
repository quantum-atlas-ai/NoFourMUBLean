import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row051

private def oHint (j : Nat) : Nat := (if j < 507 then (if j < 387 then (if j < 111 then (if j < 107 then (if j < 106 then (if j = 105 then 0x467112d71c08fff7de0b07771af88ed31bd else 0) else (if j = 106 then 0x5975d5a67d26bd14c67600791865ae9962d else 0)) else (if j < 108 then (if j = 107 then 0x48b0334b31007f671e330837ca7ccdc55c7 else 0) else (if j = 108 then 0x47f1221f770ffff64e2109788a30ddc65b5 else 0))) else (if j < 385 then (if j < 384 then (if j = 111 then 0x3bef024bd204bff5fdf307399b8456e256b else 0) else (if j = 384 then 0xa4d0a932e310e6549f0048eef9680195723 else 0)) else (if j < 386 then (if j = 385 then 0xa910a966f30ee5b492f947b0e958018d32c else 0) else (if j = 386 then 0xaa124902e40e2405ceef4ff08940018d318 else 0)))) else (if j < 469 then (if j < 467 then (if j < 388 then (if j = 387 then 0xad127966d616a275ded64fb239280189b11 else 0) else (if j = 388 then 0xa88fe8b30b10a4653af245b019880189b44 else 0)) else (if j < 468 then (if j = 467 then 0xadd218e2f313e5e4a6fe4d2fa92c018a741 else 0) else (if j = 468 then 0xae92391ad51de474caf34df08910018c331 else 0))) else (if j < 473 then (if j < 472 then (if j = 469 then 0xb2931942e21923751aec4ff229040184b2f else 0) else (if j = 472 then 0xb150a8bb1915226566e446728958017cb59 else 0)) else (if j < 474 then (if j = 473 then 0xad12a88ae218643562fe50afa918018d72e else 0) else (if j < 476 then (if j = 474 then 0xb3d44916d01f61462ace5472a8f00183b1d else 0) else (if j = 476 then 0xb514d8bad51ee3b52efc5630e8c80186734 else 0)))))) else (if j < 610 then (if j < 591 then (if j < 518 then (if j < 517 then (if j = 507 then 0xc8220a0578f6c7635ae6bf596ea801362d8 else 0) else (if j = 517 then 0x401a87b8d8d6a618a15746cedc74c0ffe14 else 0)) else (if j < 590 then (if j = 518 then 0x3f19b6d110d9e649bd01498cdc7cdbffe0c else 0) else (if j = 590 then 0x3c9ad7c8dbd3e608f94744cfccd8a6ffe0b else 0))) else (if j < 608 then (if j < 596 then (if j = 591 then 0x405a168120d666eb2cad4acecc40d7ffdfd else 0) else (if j = 596 then 0x3c1b3818e5d765d7518946ce0d24a3ffe0f else 0)) else (if j < 609 then (if j = 608 then 0x69add508ee967ff8417653674dd5e23e1ce else 0) else (if j = 609 then 0x68ed9580bb95bff8c56e50a84db1d83f5d6 else 0)))) else (if j < 614 then (if j < 612 then (if j < 611 then (if j = 610 then 0x63ee7578ffa2fff7cd335365ce79ec3ddb6 else 0) else (if j = 611 then 0x67ae9548f299bff8654c52675e31db3bdc9 else 0)) else (if j < 613 then (if j = 612 then 0x692e15410b947ff7ed6755a6fe15d83d9c8 else 0) else (if j = 613 then 0x60ee65f119a73ff7390d52a57ec5e2401ad else 0))) else (if j < 616 then (if j < 615 then (if j = 614 then 0x61aef5ed12a83ff794f950669ec9d63d5b7 else 0) else (if j = 615 then 0x5f2f75f102b27ff794e14ba6dee9e43b9b5 else 0)) else (if j < 617 then (if j = 616 then 0x656e35acf0a07ff8112f4d27ee1dd83f1d1 else 0) else (if j < 618 then (if j = 617 then 0x63edb5f4d89dbff7b5584f272dfde940dc5 else 0) else (if j = 618 then 0x557046d149bbfd64f50946e6fffde335d9f else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 373 then (if j < 317 then (if j < 238 then (if j < 136 then (if j < 103 then (if j < 101 then (if j = 99 then 0x80001849e0a52075362375210af1788c1af else 0) else (if j < 102 then (if j = 101 then 0x800018120b97de15964775a1da9966901b8 else 0) else (if j = 102 then 0x80001831b9969c26767c72e0ca955393dd9 else 0))) else (if j < 104 then (if j = 103 then 0x80001915d39b5d75f22678a16aad618cdc2 else 0) else (if j < 134 then (if j = 104 then 0x800018fe0aa4a5f4e19088a239b9e5719a2 else 0) else (if j = 134 then 0x80001a3d3c6c68e6ea3a8dd5b71de1abe19 else 0)))) else (if j < 172 then (if j < 137 then (if j = 136 then 0x800019355253e748a2788b9686e5faa2e27 else 0) else (if j < 166 then (if j = 137 then 0x80001965156f6aa79a458b9676edecab218 else 0) else (if j = 166 then 0x803e8ffd433925c4a25a3f5e0ce965ce544 else 0))) else (if j < 191 then (if j < 189 then (if j = 172 then 0x80001e06021aaae3767e905857d1ca8aa5f else 0) else (if j = 189 then 0x80001a0d4755a6d892508e55f6e9eda6625 else 0)) else (if j < 192 then (if j = 191 then 0x800018f13467eb8862208b1686e9f6aaa11 else 0) else (if j = 192 then 0x800019696e656aa72e2d8d15b721f5a9a0f else 0))))) else (if j < 262 then (if j < 248 then (if j < 241 then (if j = 238 then 0x803ffa130977e2e0e62d8348e88616e09ab else 0) else (if j < 246 then (if j = 241 then 0x803ff862c35f2803325a7f09b8b230d89ac else 0) else (if j = 246 then 0x803ffefda33168f4024d409c1d4979cb93f else 0))) else (if j < 250 then (if j = 248 then 0x803ffc55cb5f6ac51db63e9b7ca188cf55c else 0) else (if j < 251 then (if j = 250 then 0x803fff19383eeaa52a1739dc5d4d6ecbd5d else 0) else (if j = 251 then 0x803ffb926c36ab14161e505a8be1edb7d53 else 0)))) else (if j < 286 then (if j < 265 then (if j = 262 then 0x803ffed1a9342d342df5475bdc9994c6152 else 0) else (if j < 270 then (if j = 265 then 0x803ff63b18806c7319ca8088c91a16d89ab else 0) else (if j = 270 then 0x80001ca5c05562f675f87e63163d6992e92 else 0))) else (if j < 307 then (if j < 289 then (if j = 286 then 0x8000183251719fc67a436ee3e7993d98e78 else 0) else (if j = 289 then 0x80001866456e1be7864a6d6387d91f9ee78 else 0)) else (if j < 316 then (if j = 307 then 0x801174ca7892cc4ffd475fe009ad34bd9ef else 0) else (if j = 316 then 0x8000191ab4951f5980547de3fb508b82a4c else 0)))))) else (if j < 349 then (if j < 325 then (if j < 322 then (if j < 320 then (if j = 317 then 0x8000186eba995caac4437ae47b64927f653 else 0) else (if j < 321 then (if j = 320 then 0x80001892b18d9d98d4e07da41b24a97ea4d else 0) else (if j = 321 then 0x800019f264955fe5d54f85e21b20c37ba3f else 0))) else (if j < 323 then (if j = 322 then 0x80001966659a5ce6995b8322bb34c977e45 else 0) else (if j < 324 then (if j = 323 then 0x80001992929b5b58a0b68263bb4ca47a64b else 0) else (if j = 324 then 0x800017fa9a97d9da00e47ba43b3cb37ae52 else 0)))) else (if j < 328 then (if j < 326 then (if j = 325 then 0x80001976919518a7156783e3ab18c276e46 else 0) else (if j < 327 then (if j = 326 then 0x80001a824d9ddb33d9eb8c213b2ce173239 else 0) else (if j = 327 then 0x8000198e40a1181605cf86622b3ce072243 else 0))) else (if j < 331 then (if j < 330 then (if j = 328 then 0x8000196e80a114f8353c8363db50bd73a4a else 0) else (if j = 330 then 0x800016f6ce9cd1fd588677656b54a27b65a else 0)) else (if j < 348 then (if j = 331 then 0x80001a664aa057355dca8c221b34d77063e else 0) else (if j = 348 then 0x801424f2778e0c2ffd51639fb95554b79f4 else 0))))) else (if j < 356 then (if j < 352 then (if j < 350 then (if j = 349 then 0x801304d67a8a4eeffd38621f693554bb5f5 else 0) else (if j < 351 then (if j = 350 then 0x800ec4869b8ad0fffd075b5fb99d24c5df7 else 0) else (if j = 351 then 0x800ab47ea383d3fffcec561ff9a90ace9f8 else 0))) else (if j < 354 then (if j < 353 then (if j = 352 then 0x801104767886540ffd10605f493148bfdf6 else 0) else (if j = 353 then 0x800403aea083553ffd104de049eccedf1f9 else 0)) else (if j < 355 then (if j = 354 then 0x800af44a9382934ffd1b551ef96d11d45fc else 0) else (if j = 355 then 0x8006c406778493dffd36519f398cf3dc5f8 else 0)))) else (if j < 359 then (if j < 357 then (if j = 356 then 0x8000147a8c7e539f1d59485fd9d4c2e8dff else 0) else (if j < 358 then (if j = 357 then 0x80001442807dd13f9181479fe9a8c5ec5fa else 0) else (if j = 358 then 0x800663ee927952bffd614f9f9950f5dedfe else 0))) else (if j < 366 then (if j < 363 then (if j = 359 then 0x800013a2757e91cf41ba471f09c8b2f1205 else 0) else (if j = 363 then 0x8033b4322e60e09d7dd45a55489d36ffddc else 0)) else (if j < 368 then (if j = 366 then 0x803445a6015c1fbd3dd4559628ad28ffdeb else 0) else (if j = 368 then 0x803454f1ef5ea0bd2e005755f8ad34ffdde else 0))))))) else (if j < 669 then (if j < 454 then (if j < 418 then (if j < 415 then (if j < 374 then (if j = 373 then 0x800015164b80d3accdfe4d202998d7e0605 else 0) else (if j < 375 then (if j = 374 then 0x800013ee8a7593ae95c348a01994beeb206 else 0) else (if j = 375 then 0x800015b66d74d42c3e004c60a974e3de207 else 0))) else (if j < 416 then (if j = 415 then 0x8000163534a32289a62b44175a7e1d9ae49 else 0) else (if j < 417 then (if j = 416 then 0x800019ae53995804da2288a18afcf672a3f else 0) else (if j = 417 then 0x8000192e779e13767de984a34b1ce071645 else 0)))) else (if j < 441 then (if j < 419 then (if j = 418 then 0x8000183e9b9313f9856482e4fa84e570656 else 0) else (if j < 440 then (if j = 419 then 0x800018ca549e94a811ac84234af4e57164b else 0) else (if j = 440 then 0x803ff7dce5cb9d1961cc49e7da266943658 else 0))) else (if j < 450 then (if j < 442 then (if j = 441 then 0x8000145a687bcf0f4dcf45deb99cc0f3604 else 0) else (if j = 442 then 0x80001422657e0ebf49dd471f3984c6f19fc else 0)) else (if j < 451 then (if j = 450 then 0x8000154666728f6dee0d479f595cd7eca07 else 0) else (if j = 451 then 0x800015423b7e126c7a384d1fd970dde160b else 0))))) else (if j < 662 then (if j < 573 then (if j < 455 then (if j = 454 then 0x800015d26674119bbe4d4c60a948e7dee0b else 0) else (if j < 567 then (if j = 455 then 0x800016024674d05bde6b4c9fe934ede0612 else 0) else (if j = 567 then 0x8035effdce8093b5bd85d91d77edac62985 else 0))) else (if j < 660 then (if j < 659 then (if j = 573 then 0x80377ffdbf8b57054553e21cd7e58e68d73 else 0) else (if j = 659 then 0x80001881e19aa2b601ea76624b01e07e960 else 0)) else (if j < 661 then (if j = 660 then 0x800018662690a67595b374a2cad5e683952 else 0) else (if j = 661 then 0x8000183ddf9ce5a4f60878e23b19ec7e549 else 0)))) else (if j < 665 then (if j < 663 then (if j = 662 then 0x8000196dcda7e0054de57861db41d87ed55 else 0) else (if j < 664 then (if j = 663 then 0x80001899c6a21ff5922879e1fb29d77d95c else 0) else (if j = 664 then 0x80001915ef9d634539d377e23b09e38054f else 0))) else (if j < 667 then (if j < 666 then (if j = 665 then 0x8000196a17a8a245257d71a22b45df83d4d else 0) else (if j = 666 then 0x800019161da4dfa565b772a29b21d385551 else 0)) else (if j < 668 then (if j = 667 then 0x8000193643a023b4c18373e2dae1eb84d43 else 0) else (if j = 668 then 0x80001852399e655551907162eaf5ec8314d else 0)))))) else (if j < 683 then (if j < 676 then (if j < 673 then (if j < 670 then (if j = 669 then 0x80001881d2aaa2d44a2579a20b59e47e142 else 0) else (if j < 672 then (if j = 670 then 0x800019161ca9261365bf80e28a6a2574d3d else 0) else (if j = 672 then 0x80394083ff355a095f065c69d9049b73748 else 0))) else (if j < 674 then (if j = 673 then 0x803931efff2add486ae55868e9187c7b35f else 0) else (if j < 675 then (if j = 674 then 0x803a2007ce545a28defa5a68d90c817b354 else 0) else (if j = 675 then 0x80397007c0545b48def65a299904797a356 else 0)))) else (if j < 679 then (if j < 677 then (if j = 676 then 0x803880079361982962fe5d6808d4b677b3d else 0) else (if j < 678 then (if j = 677 then 0x803f1007e5469838db3a4ee8a9344a7c3ac else 0) else (if j = 678 then 0x803e928fff181d97d7284a28f9641f81bc4 else 0))) else (if j < 681 then (if j < 680 then (if j = 679 then 0x803e3007dd4259d8eb364ee97934407abad else 0) else (if j = 680 then 0x803ff29f1c54d877ab724726b9343a83fd4 else 0)) else (if j < 682 then (if j = 681 then 0x803f80075c709977cf4b4ae8192c23857c0 else 0) else (if j = 682 then 0x80387007298099e8c6f95b6778d09b7eb46 else 0))))) else (if j < 715 then (if j < 686 then (if j < 684 then (if j = 683 then 0x803bf0071e8857485b2954a6b8ec7b82776 else 0) else (if j < 685 then (if j = 684 then 0x803ff6228638dd56a792416679780d8b7ed else 0) else (if j = 685 then 0x803f2006f88257687b5e4ca769044b80fb8 else 0))) else (if j < 710 then (if j < 687 then (if j = 686 then 0x803ef0065eb0d927536c4b66b8f8288d7b3 else 0) else (if j = 687 then 0x803ae0069ea55858572656e638bc8b84b63 else 0)) else (if j < 713 then (if j = 710 then 0x803ffa41cf5f5f54e2fcbd9b099cbd919ec else 0) else (if j = 713 then 0x803ff5c9c088d9d527c341a499242192be8 else 0)))) else (if j < 718 then (if j < 716 then (if j = 715 then 0x803ff311d3add5d6a3a8472468e0518c3cd else 0) else (if j < 717 then (if j = 716 then 0x803ff31e0a93d7275b9243e629202d89bdd else 0) else (if j = 717 then 0x803ff41914bfda45bbd0436499001596bde else 0))) else (if j < 759 then (if j < 719 then (if j = 718 then 0x803ff7bca8a5d9951bf540a329003594bee else 0) else (if j = 719 then 0x803ff65105b45854efd64a2318386a8ffd9 else 0)) else (if j < 761 then (if j = 759 then 0x803ff82dbc7da0013bf4416839fa5f45e83 else 0) else (if j = 761 then 0x803ff63a2ba165f256cf45a7b9b29d36e83 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 51 oHint uHint (51+k)) 720 12 := by
  decide +kernel


theorem checked : Rows 51 52 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352))))) (append_segment (append_segment (append_segment (append_segment pass368 pass384) (append_segment pass400 (append_segment pass416 pass432))) (append_segment (append_segment pass448 (append_segment pass464 pass480)) (append_segment pass496 (append_segment pass512 pass528)))) (append_segment (append_segment (append_segment pass544 (append_segment pass560 pass576)) (append_segment pass592 (append_segment pass608 pass624))) (append_segment (append_segment pass640 (append_segment pass656 pass672)) (append_segment pass688 (append_segment pass704 pass720))))))

end Row051

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
