import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row350

private def oHint (j : Nat) : Nat := (if j < 596 then (if j < 516 then (if j < 421 then (if j < 420 then (if j = 416 then 0x3a629a215f75106ffd47c453e890b1d8d7d else 0) else (if j = 420 then 0x21640cbcee70d1bffd0be690383c50eb15d else 0)) else (if j < 512 then (if j = 421 then 0x24e1acb11471cf0ffd0eda4f387862ed974 else 0) else (if j < 514 then (if j = 512 then 0x98b1d203159f061b26be3bee99b8465f3ff else 0) else (if j = 514 then 0x7fae021ed9a61a1bc1704fa4aae47a52bff else 0)))) else (if j < 588 then (if j < 518 then (if j = 516 then 0x8a6e723efba051bb2a0b4c683a146b58fff else 0) else (if j = 518 then 0x9070e24307a08d3b0a4b416bea044c5e3ff else 0)) else (if j < 591 then (if j = 588 then 0x9ab0a2470ea143cb82b941ecc968725afff else 0) else (if j < 593 then (if j = 591 then 0x92af12c2fda00c7b3e354b69a9848b557ff else 0) else (if j = 593 then 0x9a6e530af59bc8ebae5b52e9d8b4cd49fff else 0))))) else (if j < 685 then (if j < 678 then (if j < 597 then (if j = 596 then 0x876d72b6dba394dbe59d53a5a9fca24f7ff else 0) else (if j = 597 then 0x86ee1202eaa0156b11f5522729fc6f57bff else 0)) else (if j < 679 then (if j = 678 then 0x74d60ffcb8506257f5ed7c9f686c7c6d3d2 else 0) else (if j < 680 then (if j = 679 then 0x71139e9d0843a079a9da6e61d8a0019b79b else 0) else (if j = 680 then 0x78952ffd113860f81a017be0d8347a6ebc9 else 0)))) else (if j < 724 then (if j < 718 then (if j = 685 then 0x7692edbd7831df1a0de569e4086c01a8367 else 0) else (if j = 718 then 0x7e930eae020061d9b1d26127786c22b2f08 else 0)) else (if j < 726 then (if j = 724 then 0x93eaabf5fa2525768a8b965d853fff8745b else 0) else (if j < 737 then (if j = 726 then 0x932a4c65e220a6369e8799dd4553ff7ac7f else 0) else (if j = 737 then 0x912adcbdc32567a63e7da19be52fff73c9a else 0))))))

private def uHint (j : Nat) : Nat := (if j < 492 then (if j < 434 then (if j < 395 then (if j < 387 then (if j < 385 then (if j = 384 then 0x800a5846194f7024aa5647ac26b2baed001 else 0) else (if j < 386 then (if j = 385 then 0x8007488230536eb46647472cd68eabf0801 else 0) else (if j = 386 then 0x800937be3653acd54e57472c96d2a3efc01 else 0))) else (if j < 388 then (if j = 387 then 0x8005f82e455deb64e23348ad469699f1401 else 0) else (if j < 389 then (if j = 388 then 0x800997de1257ac25e24b48ac16ea9fef801 else 0) else (if j = 389 then 0x800ec8ba236da6e7a1ab6ee6d76172ffc8f else 0)))) else (if j < 427 then (if j < 397 then (if j = 395 then 0x800e38ee2c7567273d8c6f67273d73ffc90 else 0) else (if j < 425 then (if j = 397 then 0x800c98fa61616e06bd567526c6d975ffc99 else 0) else (if j = 425 then 0x802f5bcdef5460b8b59c93e47779e6e7401 else 0))) else (if j < 430 then (if j = 427 then 0x802f4be59c6a9de87dc897a49749e2e7801 else 0) else (if j < 432 then (if j = 430 then 0x802e7bc59d635f78bdc392251779dce9001 else 0) else (if j = 432 then 0x802deba58b695d490dd68fa55789e0e9001 else 0))))) else (if j < 471 then (if j < 467 then (if j < 435 then (if j = 434 then 0x802e7bd5726add08c1f19325177ddce8801 else 0) else (if j < 466 then (if j = 435 then 0x802d5ba1596d9d98fdf48d65c79dd9ea401 else 0) else (if j = 466 then 0x800847d6395a6e141a6b456ca6a6a8f2401 else 0))) else (if j < 468 then (if j = 467 then 0x8008f7be145b2c753a67462c16de9ef3001 else 0) else (if j < 470 then (if j = 468 then 0x8007c7da1a62ec04ee54486c46bea1f1801 else 0) else (if j = 470 then 0x8007f75a405b2a953a7244acb6e68ef5401 else 0)))) else (if j < 487 then (if j < 473 then (if j = 471 then 0x8006574e55646964ea60466d56be88f4c01 else 0) else (if j < 475 then (if j = 473 then 0x800a271a215d6be5966f472bf6f6a3f0001 else 0) else (if j = 475 then 0x800866923c662925b67546ac57068bf3c01 else 0))) else (if j < 490 then (if j < 488 then (if j = 487 then 0x8032b6a7827898652e214bfa577147ffc08 else 0) else (if j = 488 then 0x803356f39e6959650a284bfa47913cffc0c else 0)) else (if j < 491 then (if j = 490 then 0x8033466b96719805de134b7ae78d39ffc08 else 0) else (if j = 491 then 0x803247777c655cc4ea0c4d79b79d2affc1e else 0)))))) else (if j < 661 then (if j < 502 then (if j < 496 then (if j < 493 then (if j = 492 then 0x803257fb8d5bda24ca304cb8f7d11dffc2d else 0) else (if j < 495 then (if j = 493 then 0x8032d7439e605755ba2c4bb9b7cd25ffc1f else 0) else (if j = 495 then 0x803236378f74dae4d22e4f39478941ffc0c else 0))) else (if j < 497 then (if j = 496 then 0x8032663b9a7816752e444df9379944ffc0c else 0) else (if j < 501 then (if j = 497 then 0x803286f3a3635aa4d2344e78d7bd32ffc19 else 0) else (if j = 501 then 0x8032067f8e6a59c5b2204eb907c12fffc17 else 0)))) else (if j < 623 then (if j < 510 then (if j = 502 then 0x8030d7477e6718953a3d4f7757ed28ffc2b else 0) else (if j < 619 then (if j = 510 then 0x8010d5a1296ea0bdda3443eb874e3bffc26 else 0) else (if j = 619 then 0x800018e66d5aad747a06676cf61d9fcad42 else 0))) else (if j < 659 then (if j = 623 then 0x800018122e537205062a5faca65180d8942 else 0) else (if j < 660 then (if j = 659 then 0x800808f6065e2b695d367063e67abee7c01 else 0) else (if j = 660 then 0x800b58de414e2f48dd2470242682c6e4c01 else 0))))) else (if j < 668 then (if j < 665 then (if j < 662 then (if j = 661 then 0x8009d8ca1f582cd8f94270a4067ecde3001 else 0) else (if j < 664 then (if j = 662 then 0x800739760169a7a8fd417164d68a8fedc01 else 0) else (if j = 664 then 0x8009b942205beb48d9367164868aa9e8c01 else 0))) else (if j < 666 then (if j = 665 then 0x8009696e24686a68e1007065267293ee401 else 0) else (if j < 667 then (if j = 666 then 0x8008195a2b66a7c8b13b6fe5869680ef801 else 0) else (if j = 667 then 0x800959724d5b6c285511722526729eea001 else 0)))) else (if j < 761 then (if j < 752 then (if j = 668 then 0x800858e23e5bae68f4f77124664ac9e5c01 else 0) else (if j < 753 then (if j = 752 then 0x8010a5e23d83e1db71424c660951c8ffc52 else 0) else (if j = 753 then 0x8011a63e488521cb8d164ba64951c6ffc52 else 0))) else (if j < 778 then (if j < 762 then (if j = 761 then 0x801296526683dfcbb90d4aa6c951c8ffc4c else 0) else (if j = 762 then 0x80152592907b9e0ccd0d4d26f941bbffc51 else 0)) else (if j < 780 then (if j = 778 then 0x8002d709676d6206b3594a2149e5e4ffc62 else 0) else (if j = 780 then 0x800016e15d82e445a3364aa05a15f0fb069 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 350 oHint uHint (350+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 350 oHint uHint (350+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 350 oHint uHint (350+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 350 oHint uHint (350+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 350 oHint uHint (350+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 350 oHint uHint (350+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 350 oHint uHint (350+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 350 oHint uHint (350+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 350 oHint uHint (350+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 350 oHint uHint (350+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 350 oHint uHint (350+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 350 oHint uHint (350+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 350 oHint uHint (350+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 350 oHint uHint (350+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 350 oHint uHint (350+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 350 oHint uHint (350+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 350 oHint uHint (350+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 350 oHint uHint (350+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 350 oHint uHint (350+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 350 oHint uHint (350+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 350 oHint uHint (350+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 350 oHint uHint (350+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 350 oHint uHint (350+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 350 oHint uHint (350+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 350 oHint uHint (350+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 350 oHint uHint (350+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 350 oHint uHint (350+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 350 oHint uHint (350+k)) 432 1 := by
  decide +kernel


theorem checked : Rows 350 351 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment pass112 (append_segment pass128 pass144)) (append_segment (append_segment pass160 pass176) (append_segment pass192 pass208)))) (append_segment (append_segment (append_segment pass224 (append_segment pass240 pass256)) (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320))) (append_segment (append_segment pass336 (append_segment pass352 pass368)) (append_segment (append_segment pass384 pass400) (append_segment pass416 pass432)))))

end Row350

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
