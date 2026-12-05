import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row048

private def oHint (j : Nat) : Nat := (if j < 474 then (if j < 467 then (if j < 387 then (if j < 385 then (if j = 384 then 0x9f8878df370062d33b903ff937c80173790 else 0) else (if j < 386 then (if j = 385 then 0xa308091b51006152f78d3dbb37a02366395 else 0) else (if j = 386 then 0xa58a28873c005fc49b7748fa979c1b6637d else 0))) else (if j < 388 then (if j = 387 then 0xacc8492742005d745f7b447f1748085cb91 else 0) else (if j < 466 then (if j = 388 then 0xa40708276e005fb403853c7af7e00b61fb7 else 0) else (if j = 466 then 0xad4988f7360261e2bfae46fbe7240168f9c else 0)))) else (if j < 470 then (if j < 468 then (if j = 467 then 0xacc7d86b720061d2aba53ffb076808603cf else 0) else (if j < 469 then (if j = 468 then 0xaf07f8bf430a6052ef9d41fca72c0162bbb else 0) else (if j = 469 then 0xb5c748f371009e42d3af3ffff6f80e523ce else 0))) else (if j < 472 then (if j < 471 then (if j = 470 then 0xafcae85b58005f93f7934c3b87382a5ab99 else 0) else (if j = 471 then 0xb7cb58cf37005d449b90517f66cc0657f8e else 0)) else (if j < 473 then (if j = 472 then 0xb185781fa3005c83c39438ff977417497ea else 0) else (if j = 473 then 0xac4997ef4807e043f79647fa976001663ab else 0))))) else (if j < 611 then (if j < 507 then (if j < 475 then (if j = 474 then 0xb889b89f440b9bf4ab744abff6e01350fab else 0) else (if j < 476 then (if j = 475 then 0xb84b37e348055e44879e4ffdc6e001593ab else 0) else (if j = 476 then 0xbbc9782762095f22efbb487e26bc01557db else 0))) else (if j < 609 then (if j < 608 then (if j = 507 then 0xd7d71ae147ffc3a29f2dd9d6df6c1f05310 else 0) else (if j = 608 then 0x6bad85c8f78c7ff8296a6da33d16512e9b1 else 0)) else (if j < 610 then (if j = 609 then 0x6cad75e8cf8d3ff8ad676c24dcc64f2b9be else 0) else (if j = 610 then 0x666de64906957ff7c1306ea11d926030999 else 0)))) else (if j < 614 then (if j < 612 then (if j = 611 then 0x6aedf5f8ff8e3ff851466f22fd32552bdae else 0) else (if j < 613 then (if j = 612 then 0x6bad85fd1689bff7d55e6f22ed5e3e2f9af else 0) else (if j = 613 then 0x646dd69d22987ff735136c610e024832d97 else 0))) else (if j < 616 then (if j < 615 then (if j = 614 then 0x66ee36791f987ff79d066d224dbe492d9a3 else 0) else (if j = 615 then 0x63eeb6850aa17ff7b4ef6aa20dca642b59c else 0)) else (if j < 617 then (if j = 616 then 0x68edf634fa94bff819306923fd4a4b2c9b7 else 0) else (if j = 617 then 0x65adb668d895bff801466b22dd3a622fda1 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 589 then (if j < 349 then (if j < 187 then (if j < 136 then (if j < 102 then (if j < 101 then (if j = 99 then 0x80001891e4a89cc4f64e7ae228c5f971e00 else 0) else (if j = 101 then 0x8000185e0b9c5a656a6b7b633875e375608 else 0)) else (if j < 103 then (if j = 102 then 0x80001875c59b18d6229d7962886dd077e26 else 0) else (if j = 103 then 0x8000194ddba019d5aa4c7ea2c885e271e10 else 0))) else (if j < 172 then (if j < 166 then (if j = 136 then 0x800019951745a7b8debc9ad4640e918be8b else 0) else (if j = 166 then 0x803f7ffd5d43e374664341deea61eeba59b else 0)) else (if j < 186 then (if j = 172 then 0x80001d92290d2ca34a969c96c6622b75a9c else 0) else (if j = 186 then 0x8000195db95be4d78e4b91d755b26a77a9d else 0)))) else (if j < 241 then (if j < 191 then (if j < 189 then (if j = 187 then 0x800019d956662298465c9218b57a567b297 else 0) else (if j = 189 then 0x80001a710f48a6f8c2929dd40416838ea87 else 0)) else (if j < 238 then (if j = 191 then 0x80001948f55c6bd89a639994c4168293e7b else 0) else (if j = 238 then 0x803ffa131c741e718249700aa8a5dfdae1e else 0))) else (if j < 265 then (if j < 250 then (if j = 241 then 0x803ff876e35ca303827b6b8b48d9f5d3e21 else 0) else (if j = 250 then 0x803ffee5534d283515f73e9d4aa5fcb51b8 else 0)) else (if j < 286 then (if j = 265 then 0x803ff60b357ce87361f46d8a3941e2d1e23 else 0) else (if j < 289 then (if j = 286 then 0x8000186e696821f5466b84e8143a155e2d0 else 0) else (if j = 289 then 0x800018b65d641de6766c8327d49ded646d0 else 0)))))) else (if j < 442 then (if j < 357 then (if j < 354 then (if j < 352 then (if j = 349 then 0x801184f27b884f3ffd3462a028ad67b1a1d else 0) else (if j = 352 then 0x800f648e7984543ffd0e60e018955fb4a22 else 0)) else (if j < 355 then (if j = 354 then 0x8007b45e947f52cffd2a552058892dc5e3c else 0) else (if j = 355 then 0x8002b412788212bffd525160c88914cc242 else 0))) else (if j < 374 then (if j < 358 then (if j = 357 then 0x800014d6737ad12e75bf4ee1a85114cca4b else 0) else (if j = 358 then 0x800293fe9775912ffd824e61587108d0e45 else 0)) else (if j < 440 then (if j = 374 then 0x8000149e7a7313ed5dfd5021f8450dcae52 else 0) else (if j < 441 then (if j = 440 then 0x803ff708d2c95f09f1d762e8e8c2db2364f else 0) else (if j = 441 then 0x800014ea5b78cf4e3a074ce0e84d08d2e54 else 0))))) else (if j < 514 then (if j < 455 then (if j < 450 then (if j = 442 then 0x8000149a5e7b4e1e7a124ce128310dd3250 else 0) else (if j = 450 then 0x800015ae5f708f2d0e3f4de168191ace656 else 0)) else (if j < 513 then (if j = 455 then 0x8000163e4872d01b568a5221b7f533c3e5c else 0) else (if j = 513 then 0x800017166f618dfa9abb81227463454da53 else 0))) else (if j < 584 then (if j < 516 then (if j = 514 then 0x8000174a6a64ce19dad580e2746f3950651 else 0) else (if j = 516 then 0x80001796785358b8ca9686e3648b374664b else 0)) else (if j < 585 then (if j = 584 then 0x8007a50e5186460ffded76e0b572e66664e else 0) else (if j < 586 then (if j = 585 then 0x800014a2617b020fc67177a1044f5156e68 else 0) else (if j = 586 then 0x800016666b6cce3c62487de1f4a73451259 else 0))))))) else (if j < 684 then (if j < 675 then (if j < 669 then (if j < 598 then (if j < 594 then (if j = 589 then 0x8000158e417d04ce1e8b7861346f4059261 else 0) else (if j = 594 then 0x8000162a5466cf9b62b17f61d4674b4e65a else 0)) else (if j < 665 then (if j = 598 then 0x8000171e5a5c5189b6e482a2046b444d255 else 0) else (if j = 665 then 0x80001989f89ea2a5b5938261195a3f681ae else 0))) else (if j < 673 then (if j < 672 then (if j = 669 then 0x800018b9b59fa2b5023489e039624863da7 else 0) else (if j = 672 then 0x803aa053ff32d9499322732b86d14d42f77 else 0)) else (if j < 674 then (if j = 673 then 0x803ab1bbff291c7893016feac6c53748b8f else 0) else (if j = 674 then 0x803ae007c45119a91f1072ea66c54148b7f else 0)))) else (if j < 679 then (if j < 677 then (if j < 676 then (if j = 675 then 0x8039e007b852da79070e72ab46ad3e4737e else 0) else (if j = 676 then 0x8038f0078d5ed7b9970e736966c5654a361 else 0)) else (if j < 678 then (if j = 677 then 0x803f4007db4497d927456c6a468135427cf else 0) else (if j = 678 then 0x803ef20fff1e1c48233968aae6711b447ea else 0))) else (if j < 681 then (if j < 680 then (if j = 679 then 0x803db007d44419191b3e6ceb267134413c8 else 0) else (if j = 680 then 0x803ff1f33e5357d82f6f66a8b6553546ff3 else 0)) else (if j < 682 then (if j = 681 then 0x803e8007626c98e83b4b6b29e65125487d7 else 0) else (if j < 683 then (if j = 682 then 0x803880072e7bd938ff0a726916a5544eb6a else 0) else (if j = 683 then 0x803bd00724815708bb326ea86691484df97 else 0)))))) else (if j < 718 then (if j < 710 then (if j < 686 then (if j < 685 then (if j = 684 then 0x803ef482d141db87538063688655274afff else 0) else (if j = 685 then 0x803da007107c9718d3556b29165543477c7 else 0)) else (if j < 687 then (if j = 686 then 0x803d400687a49897d7656aa8c63d24507c7 else 0) else (if j = 687 then 0x803a6006b09d17d8af2f6f2806814f51b83 else 0))) else (if j < 715 then (if j < 713 then (if j = 710 then 0x803ffb3dc47758544ef9cbdc37194976a23 else 0) else (if j = 713 then 0x803f54222784d8c62fac626706352652fff else 0)) else (if j < 716 then (if j = 715 then 0x803ff22a1ca4153753a36426c63d36507f0 else 0) else (if j < 717 then (if j = 716 then 0x803f81fa658d55f7f38c642896293048fff else 0) else (if j = 717 then 0x803f42c189b598e683c462e7661913553ff else 0))))) else (if j < 723 then (if j < 720 then (if j < 719 then (if j = 718 then 0x803f05b53ba0185613d65fa5c6492b577ff else 0) else (if j = 719 then 0x803ff4cd65add705d7d16165f68d095efe3 else 0)) else (if j < 722 then (if j = 720 then 0x803d482c9c9d57c5b7fe63a1c589f63ffff else 0) else (if j = 722 then 0x803d3900e38757c55ff4616195c1d3477ff else 0))) else (if j < 732 then (if j < 724 then (if j = 723 then 0x803e37c484a79b6503ff5da586690661ffc else 0) else (if j = 724 then 0x803d3690c9ab56b5f7ff65e10556113d7ff else 0)) else (if j < 733 then (if j = 732 then 0x803cd60538a11585eff164e0557df9447ff else 0) else (if j < 762 then (if j = 733 then 0x803ca6f9508b56e5dbe662e0c5c1d149bff else 0) else (if j = 762 then 0x803ff4127993e4468a4c6ca485a7d610688 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 48 oHint uHint (48+k)) 720 15 := by
  decide +kernel


theorem checked : Rows 48 49 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352))))) (append_segment (append_segment (append_segment (append_segment pass368 pass384) (append_segment pass400 (append_segment pass416 pass432))) (append_segment (append_segment pass448 (append_segment pass464 pass480)) (append_segment pass496 (append_segment pass512 pass528)))) (append_segment (append_segment (append_segment pass544 (append_segment pass560 pass576)) (append_segment pass592 (append_segment pass608 pass624))) (append_segment (append_segment pass640 (append_segment pass656 pass672)) (append_segment pass688 (append_segment pass704 pass720))))))

end Row048

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
