import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row044

private def oHint (j : Nat) : Nat := (if j < 474 then (if j < 467 then (if j < 387 then (if j < 385 then (if j = 384 then 0x9d8978974a05a4433b6346f4b8600175790 else 0) else (if j < 386 then (if j = 385 then 0xa30888eb69006332eb6944b798240d68ba1 else 0) else (if j = 386 then 0xa50a184b590061546f5d4c7758240568b90 else 0))) else (if j < 388 then (if j = 387 then 0xaac8e8d35803df544357497ad7dc0160b98 else 0) else (if j < 466 then (if j = 388 then 0xa28737cb8f02a193df6041f698800163bc5 else 0) else (if j = 466 then 0xab0b28c33a0863530f774f3737ac016db95 else 0)))) else (if j < 470 then (if j < 468 then (if j = 467 then 0xab4908338003e3a2c775483677f00163fd2 else 0) else (if j < 469 then (if j = 468 then 0xac88e86b5a0ee1f2f36f4837e7c40165fbf else 0) else (if j = 469 then 0xb44878b37f036082eb7e47bb677c01577d2 else 0))) else (if j < 472 then (if j < 471 then (if j = 470 then 0xafcba83766006183ff6e51f817a8125efa7 else 0) else (if j = 471 then 0xb50c58973e051f349f6555fb075c015eb8d else 0)) else (if j < 473 then (if j = 472 then 0xb10587bfc8009ec3976e3e7b5808064b7ff else 0) else (if j = 473 then 0xaa0a47a75d0ca1b3f76a4cf607f401693b1 else 0))))) else (if j < 611 then (if j < 507 then (if j < 475 then (if j = 474 then 0xb7498847650b5df46f5a4d3c377801547bd else 0) else (if j < 476 then (if j = 475 then 0xb54c07af550a9ff4837054792774015e7ad else 0) else (if j = 476 then 0xb90ac7ef6d0d61231b834ef93748015afdb else 0))) else (if j < 609 then (if j < 608 then (if j = 507 then 0xd61a0ac959ff44d2a70ecf197ee4011231e else 0) else (if j = 608 then 0x6aee2570e98ffff859756de4ccea542c5a7 else 0)) else (if j < 610 then (if j = 609 then 0x6aadf5acbe90bff8d96e6c662ca64f2adb1 else 0) else (if j = 610 then 0x66aea5d4fc98fff7ed3e6ee32d62642c190 else 0)))) else (if j < 614 then (if j < 612 then (if j = 611 then 0x6a2ea598f391fff879516f24dd0a5628da4 else 0) else (if j < 613 then (if j = 612 then 0x6b6e25990b8d3ff7fd696ee4ad32402cda7 else 0) else (if j = 613 then 0x64eea629199cbff759206c234dce4a2e591 else 0))) else (if j < 616 then (if j < 615 then (if j = 614 then 0x66af160d159d7ff7bd116ca48d964829d9b else 0) else (if j = 615 then 0x63efb60d00a6fff7d4fb6a247d9a6526993 else 0)) else (if j < 617 then (if j = 616 then 0x67eea5d0ed997ff8413a68a5cd1e4c29daf else 0) else (if j = 617 then 0x642e5620c998fff829526ae47d0e692cd97 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 450 then (if j < 189 then (if j < 144 then (if j < 103 then (if j < 101 then (if j = 99 then 0x800018c5f2a79ea4a62f89e119a1d6775ab else 0) else (if j < 102 then (if j = 101 then 0x80001892199b1c65124d89a20955c07adb6 else 0) else (if j = 102 then 0x800018a5cf9a1a85de8287611945ae7ddd9 else 0))) else (if j < 136 then (if j < 104 then (if j = 103 then 0x80001981e79f1ba55e2f8ca19961bf779bf else 0) else (if j = 104 then 0x8000193e17a464e4819e88a219d1f66e99b else 0)) else (if j < 140 then (if j = 136 then 0x800019952749a808ca9ba2d4d4d25998a38 else 0) else (if j = 140 then 0x8000198e8d7cd5f9e1439a25f6a2008717b else 0)))) else (if j < 166 then (if j < 146 then (if j = 144 then 0x800019f2467c54395db29b64174deb8c565 else 0) else (if j < 151 then (if j = 146 then 0x800019ae4788d5a8e99999e42779e58a96c else 0) else (if j = 151 then 0x80001a39bd8f5896d6389d62d7d20b7518c else 0))) else (if j < 186 then (if j < 172 then (if j = 166 then 0x803fffad593ce5742268581d3bc9c4b7538 else 0) else (if j = 172 then 0x80001e963003ebe34e7f9f18a695d587e74 else 0)) else (if j < 187 then (if j = 186 then 0x800019d5cc5863c79a38991926121686a60 else 0) else (if j = 187 then 0x80001a3d6f62a1885247969a65ba0f8866a else 0))))) else (if j < 289 then (if j < 241 then (if j < 191 then (if j = 189 then 0x80001a7d1d4c2778b670a59454d6499be37 else 0) else (if j < 238 then (if j = 191 then 0x80001951075fec388a3fa19524e649a0628 else 0) else (if j = 238 then 0x803ff9ff1680dd410a51754ac9a994df9fb else 0))) else (if j < 265 then (if j < 250 then (if j = 241 then 0x803ff83ad3682283368772cb69d5abd81fa else 0) else (if j = 250 then 0x803ffe854f462a14da20561b7bfdd5b1158 else 0)) else (if j < 286 then (if j = 265 then 0x803ff5af248be86325f0758a9a3d96d59f8 else 0) else (if j = 286 then 0x800018a6676ae1357e538e66551dc970e8e else 0)))) else (if j < 358 then (if j < 352 then (if j < 349 then (if j = 289 then 0x800018de5c66dd669e558c66057da476691 else 0) else (if j = 349 then 0x801194da7d8a8f1ffd316760190d47b2a0d else 0)) else (if j < 357 then (if j = 352 then 0x800f54727b86d3fffd0e662029053ab660f else 0) else (if j = 357 then 0x800014ae757e516e6db559a198fcdacfa22 else 0))) else (if j < 441 then (if j < 440 then (if j = 358 then 0x800293d29979515ffd7757613910d4d2a26 else 0) else (if j = 440 then 0x803ff6e4ccc2604a15e46726687af12f631 else 0)) else (if j < 442 then (if j = 441 then 0x800014ca5d7c0fae39f957e098fcd1d562d else 0) else (if j = 442 then 0x80001472607ece4e6e0a582118e4d0d6626 else 0)))))) else (if j < 674 then (if j < 664 then (if j < 585 then (if j < 510 then (if j = 450 then 0x800015926073cf9d0a32596118bce5d122d else 0) else (if j < 574 then (if j = 510 then 0x800019ad7c7418dc65a6b8aa34cdfb6a1a2 else 0) else (if j = 574 then 0x80374ffdc37fd715417ce35d36ba045ad7c else 0))) else (if j < 662 then (if j < 661 then (if j = 585 then 0x8000157a5b78044e5a8688e2a52ae85ea16 else 0) else (if j = 661 then 0x8000189dc095a5951a2492a109d63b6615e else 0)) else (if j < 663 then (if j = 662 then 0x800019b1af9ea0956e0693a0a9ee266516f else 0) else (if j = 663 then 0x800018e5ab98e045ba4693a0b9d62765576 else 0)))) else (if j < 668 then (if j < 666 then (if j < 665 then (if j = 664 then 0x80001965cf95a38555f492a109c63267165 else 0) else (if j = 665 then 0x800019a9f8a062a539a28d212a062869d65 else 0)) else (if j < 667 then (if j = 666 then 0x8000194e019c600579db8d6179e21d6c16b else 0) else (if j = 667 then 0x800019762598a3e4d5a88c61c9d62a6d15b else 0))) else (if j < 672 then (if j < 669 then (if j = 668 then 0x8000189e1b97654565b28961d9ee2b6c963 else 0) else (if j = 669 then 0x800018d1b8a1e31476409320ea162e65d5c else 0)) else (if j < 673 then (if j = 672 then 0x80383043ff385a097b087a6ad70d0c5534e else 0) else (if j = 673 then 0x8037e1a3ff2f9d388ee177a9e708f75bb61 else 0))))) else (if j < 682 then (if j < 677 then (if j < 675 then (if j = 674 then 0x80383007c3565a790af27a29b705005b751 else 0) else (if j < 676 then (if j = 675 then 0x80376007b6581b48faf07a2a66f4fd59f51 else 0) else (if j = 676 then 0x803690078c6358897ef47aa8b701295ab38 else 0))) else (if j < 680 then (if j < 679 then (if j = 677 then 0x803b9007d74b98f9171d75e956d0ee57f94 else 0) else (if j = 679 then 0x803a6007cf4ada290f18766a06c8ec5678f else 0)) else (if j < 681 then (if j = 680 then 0x803ff1136654d8182f726f68b688c257bf1 else 0) else (if j = 681 then 0x803b000760725a083b2274e8d6acdb5df9c else 0)))) else (if j < 687 then (if j < 685 then (if j < 683 then (if j = 682 then 0x803630072e7fda18f2ee79a866ed175f341 else 0) else (if j = 683 then 0x8038d00725859818af1076e7a6dd0660367 else 0)) else (if j < 686 then (if j = 685 then 0x803a60070d81d838c73074e816b0fa5b791 else 0) else (if j = 686 then 0x803a400688a919b7d73e7427c6a4da64392 else 0))) else (if j < 715 then (if j < 710 then (if j = 687 then 0x8037e006b2a058d89f11772746d50c62b59 else 0) else (if j = 710 then 0x803ffb39c1719ae43eefc9dbd8013878203 else 0)) else (if j < 762 then (if j = 715 then 0x803ff1621eaed56737ab6c269674c560bf3 else 0) else (if j = 762 then 0x803ff36a8f922376ee5c81a45623c31062b else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 44 oHint uHint (44+k)) 736 3 := by
  decide +kernel


theorem checked : Rows 44 45 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352))))) (append_segment (append_segment (append_segment (append_segment pass368 (append_segment pass384 pass400)) (append_segment pass416 (append_segment pass432 pass448))) (append_segment (append_segment pass464 (append_segment pass480 pass496)) (append_segment pass512 (append_segment pass528 pass544)))) (append_segment (append_segment (append_segment pass560 (append_segment pass576 pass592)) (append_segment pass608 (append_segment pass624 pass640))) (append_segment (append_segment pass656 (append_segment pass672 pass688)) (append_segment pass704 (append_segment pass720 pass736))))))

end Row044

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
