import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row371

private def oHint (j : Nat) : Nat := (if j < 571 then (if j < 549 then (if j < 536 then (if j < 533 then (if j < 532 then (if j = 531 then 0x797c939cc7f1fff4d54d28591f1bb68083a else 0) else (if j = 532 then 0x77bcd4645efafff3d59e201bef0fcb80817 else 0)) else (if j < 534 then (if j = 533 then 0x74bcc3f05ff87ff4b58b2bd9bf33bd7bc26 else 0) else (if j < 535 then (if j = 534 then 0x707c448060f33fc4d578259daef39c87c01 else 0) else (if j = 535 then 0x6afb15743beebff49582235f6f23718a401 else 0)))) else (if j < 545 then (if j < 543 then (if j = 536 then 0x79bd537cfcfffaa4ad481ada6fb3c376054 else 0) else (if j < 544 then (if j = 543 then 0x71bbd55008fcbcc415d1215f9e8bc480401 else 0) else (if j = 544 then 0x77bc847856fffd1429a51f9bdef7e173842 else 0))) else (if j < 546 then (if j = 545 then 0x72f8664401f17a03d2072c9fbdcf8e7fc39 else 0) else (if j < 547 then (if j = 546 then 0x6fbd54f83dffff14397d14df2f67c77d00e else 0) else (if j = 547 then 0x6bb9766407ec3ce41dcf27e18e576e8a801 else 0))))) else (if j < 565 then (if j < 562 then (if j < 550 then (if j = 549 then 0x6f78c64401ee7c73f9e42b9ece77738003c else 0) else (if j < 551 then (if j = 550 then 0x6b38362801e8fbd4e5d1331f8e3f5b84c27 else 0) else (if j = 551 then 0x6476a72001e0f9a535c330238deb298c81c else 0))) else (if j < 563 then (if j = 562 then 0xae90effe563a06ca61b99bcdc545d8e15ef else 0) else (if j < 564 then (if j = 563 then 0xacd08ffe0637492a99e2a08e74f1b5e85ef else 0) else (if j = 564 then 0xaf90dffe322b4b6a51d1990ce579c9e89f0 else 0)))) else (if j < 568 then (if j < 566 then (if j = 565 then 0xab50affe2d3c4ab9c5c198ce7545bfe49fe else 0) else (if j < 567 then (if j = 566 then 0xac517ffdfe35caf9f9f8920fd531bbe9df7 else 0) else (if j = 567 then 0xaa925ffe5e4985e9b1aa914fb581ebd95f8 else 0))) else (if j < 569 then (if j = 568 then 0xaa11affe20450a2949d18e50a545c7e1e08 else 0) else (if j < 570 then (if j = 569 then 0xab523ffe234486a9fddc9490851dd0e01f9 else 0) else (if j = 570 then 0xb1902ffe2e334c3a0dbaa3cbb509b0e860c else 0)))))) else (if j < 693 then (if j < 635 then (if j < 574 then (if j < 572 then (if j = 571 then 0xabd0dffe06440909e1de9c1004b9afe5209 else 0) else (if j < 573 then (if j = 572 then 0xb3d1cffe383a07ca79c0a10c54fdcfe4600 else 0) else (if j = 573 then 0xad110ffe4d4a48498d9f9d8e64fdc8dde0f else 0))) else (if j < 633 then (if j = 574 then 0xb0916ffe523e0a6969af948db54dd3e3209 else 0) else (if j < 634 then (if j = 633 then 0x29d3460de399466707feffd78b747032680 else 0) else (if j = 634 then 0x2a5236a21c88c69683fffc582b487139a72 else 0)))) else (if j < 690 then (if j < 688 then (if j = 635 then 0x37d0a632387d4a56d7deffd6ba70733ee9a else 0) else (if j < 689 then (if j = 688 then 0x47d0572a516fcad73b9effd499b4a84a688 else 0) else (if j = 689 then 0x3a1236fe0d8c062777b8ffd5fa84a63da71 else 0))) else (if j < 691 then (if j = 690 then 0x3e9135e5ef9b4657dfc1ffd41aa4a23ba92 else 0) else (if j < 692 then (if j = 691 then 0x2ed015f2059c0406fffffed5bb847833e8f else 0) else (if j = 692 then 0x435066c5e4a502882b98ffd3aa78c938e87 else 0))))) else (if j < 699 then (if j < 696 then (if j < 694 then (if j = 693 then 0x491077161b8408b7c789ffd459bcbe43e8c else 0) else (if j < 695 then (if j = 694 then 0x520f470a247a0b979789ffd26970bc4b2a2 else 0) else (if j = 695 then 0x580f96ddee918818676fffd0a96ce34969e else 0))) else (if j < 697 then (if j = 696 then 0x424eb6060a93479763c9ffd37a80973e2a8 else 0) else (if j < 698 then (if j = 697 then 0x39cfe6fdfc95857747baffd65a849c36693 else 0) else (if j = 698 then 0x4a8f077e4f6ecaa76389ffd4e974b145a9b else 0)))) else (if j < 702 then (if j < 700 then (if j = 699 then 0x4a8e16c1c697897783a9ffd309f0aa3e2be else 0) else (if j < 701 then (if j = 700 then 0x588f1845d58409d7e36bffd1a930e548e9d else 0) else (if j = 701 then 0x5a0e188daa7b4e572b8fffd11918c04cac4 else 0))) else (if j < 703 then (if j = 702 then 0x520d56f1b4a246b7a7a8ffd09a00c3402be else 0) else (if j < 705 then (if j = 703 then 0x5b0e774962a988485384ffcf7980e343ac1 else 0) else (if j = 705 then 0x594da90928a747b78b93ffd04974e4406c4 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 521 then (if j < 461 then (if j < 458 then (if j < 421 then (if j = 420 then 0x803ff88d577a36006f213faa16af6a8cd14 else 0) else (if j < 440 then (if j = 421 then 0x803ff795a06de3b4078a44ebb6bb508c501 else 0) else (if j = 440 then 0x803ff5ace08aae28729166eb171af872526 else 0))) else (if j < 459 then (if j = 458 then 0x803ff8e5136e3665c227552ddad13684dcb else 0) else (if j < 460 then (if j = 459 then 0x803ff7218083aff55e555d6c0b1549805ba else 0) else (if j = 460 then 0x803ff5d9647f2e65fec65e2d0b254e781c1 else 0)))) else (if j < 464 then (if j < 462 then (if j = 461 then 0x803ff7d92585f0355e755d6e6ac5417cdbd else 0) else (if j < 463 then (if j = 462 then 0x803ff6f152767365ca7150ec0b8950849b5 else 0) else (if j = 463 then 0x803ff6b5598f2cd59e8b552ceb6d62801a0 else 0))) else (if j < 508 then (if j < 465 then (if j = 464 then 0x803ff6f5456c3425d6965aad0b0d3a7d9d1 else 0) else (if j = 465 then 0x803ff699177a318626ba52edab61547d5b8 else 0)) else (if j < 509 then (if j = 508 then 0x803ff791327a2e969a74532dbb21587e5bd else 0) else (if j = 509 then 0x803ff778ee64f35716a751ae8b0d4a7bdd1 else 0))))) else (if j < 640 then (if j < 587 then (if j < 527 then (if j = 521 then 0x8000153e3e6e29bb913d6cd7a78aa0a6db0 else 0) else (if j < 584 then (if j = 527 then 0x800016d1da6e696add6b6cd8278e96a69b2 else 0) else (if j = 584 then 0x803b4439ccffc8af94b1714e7fd245525d7 else 0))) else (if j < 595 then (if j < 589 then (if j = 587 then 0x8038843dd5fbc56ffccf7a4f5f063b549da else 0) else (if j = 589 then 0x803ba62581f8cacab1b36191bffe42551cc else 0)) else (if j < 596 then (if j = 595 then 0x803b270146f60f28aa005d938ffe3a545cc else 0) else (if j = 596 then 0x803b47197af114277dd461929ffe2b579cb else 0)))) else (if j < 687 then (if j < 658 then (if j = 640 then 0x800016819c939959ba743e68cae60f8b984 else 0) else (if j < 685 then (if j = 658 then 0x803ff52da2d6af5758ed6cca7ece9c591f9 else 0) else (if j = 685 then 0x80001c7094a027250a21b8d478e22f5b602 else 0))) else (if j < 719 then (if j < 710 then (if j = 687 then 0x80001ae8dba666257a14b31519022f5ddfd else 0) else (if j = 710 then 0x800014b9d89e9b16ef1134ae2ade0f8a960 else 0)) else (if j < 750 then (if j = 719 then 0x80041ffc628de693622fc7d7288a055c9d8 else 0) else (if j = 750 then 0x800dcffcec4ee6752a28602599723c75dbe else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 371 oHint uHint (371+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 371 oHint uHint (371+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 371 oHint uHint (371+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 371 oHint uHint (371+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 371 oHint uHint (371+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 371 oHint uHint (371+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 371 oHint uHint (371+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 371 oHint uHint (371+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 371 oHint uHint (371+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 371 oHint uHint (371+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 371 oHint uHint (371+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 371 oHint uHint (371+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 371 oHint uHint (371+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 371 oHint uHint (371+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 371 oHint uHint (371+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 371 oHint uHint (371+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 371 oHint uHint (371+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 371 oHint uHint (371+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 371 oHint uHint (371+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 371 oHint uHint (371+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 371 oHint uHint (371+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 371 oHint uHint (371+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 371 oHint uHint (371+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 371 oHint uHint (371+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 371 oHint uHint (371+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 371 oHint uHint (371+k)) 400 12 := by
  decide +kernel


theorem checked : Rows 371 372 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)))) (append_segment (append_segment (append_segment pass208 (append_segment pass224 pass240)) (append_segment pass256 (append_segment pass272 pass288))) (append_segment (append_segment pass304 (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 pass400)))))

end Row371

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
