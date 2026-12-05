import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row276

private def oHint (j : Nat) : Nat := (if j < 585 then (if j < 511 then (if j < 464 then (if j < 460 then (if j < 459 then (if j = 458 then 0x79f3d5249ba9960ffe10758b0e01df925d4 else 0) else (if j = 459 then 0x80336534d2a6555ffdef7d896e0a0a8c1ba else 0)) else (if j < 461 then (if j = 460 then 0x7d3414f0b7a456dffe0a83088e1e0d815d3 else 0) else (if j < 463 then (if j = 461 then 0x77f3e56487ab172ffdfd7a4a4e4df4865d5 else 0) else (if j = 463 then 0x7df3b5a0baa893effdfa7fc91e3629819b4 else 0)))) else (if j < 508 then (if j < 465 then (if j = 464 then 0x7bb3b4acb9a456bffe197fc9ede5f1881da else 0) else (if j = 465 then 0x7973f51c9ca7156ffe2582099e12107cdd9 else 0)) else (if j < 509 then (if j = 508 then 0x7e73e570aba4959ffe097cc93df60d869d6 else 0) else (if j < 510 then (if j = 509 then 0x7a33d5088ea2175ffe2e7f0a3db1f681df9 else 0) else (if j = 510 then 0x7176a67077b794fffdbc7986beb9d37a643 else 0))))) else (if j < 516 then (if j < 513 then (if j < 512 then (if j = 511 then 0xb96a5b0dae6b4fdffce2ae57776c6cf95a5 else 0) else (if j = 512 then 0xb6ea9b55a96a4f3f4110a757b7a035ffdcb else 0)) else (if j < 514 then (if j = 513 then 0xbe6b1b29a765125ffcd3b597376471ff572 else 0) else (if j < 515 then (if j = 514 then 0xc12c2b51946253fffccfbf16c7349df7d51 else 0) else (if j = 515 then 0xbf6c3b319362924ffcf0c2d6d74086f0971 else 0)))) else (if j < 518 then (if j < 517 then (if j = 516 then 0xbaeb6b35a16052bf2519b298877849ffd88 else 0) else (if j = 517 then 0xbdabeb3d9666927ffcd6be18370c53f898e else 0)) else (if j < 519 then (if j = 518 then 0xbd2c3b6d9666d09ffce7b857a72843fadad else 0) else (if j < 584 then (if j = 519 then 0xc06ceb218160d40ffcf3cbd6b724bbe654a else 0) else (if j = 584 then 0xa8a7a9b9c27e4faffcd799d887dcb9e31d8 else 0)))))) else (if j < 595 then (if j < 590 then (if j < 587 then (if j < 586 then (if j = 585 then 0xb3e94a65c06d942fb0bfa09887b06effda0 else 0) else (if j = 586 then 0xb5298ac1b371cf4ffcdda658479054fedb1 else 0)) else (if j < 588 then (if j = 587 then 0xa82759f9b083890ffd2d98d947c4b1e55d4 else 0) else (if j < 589 then (if j = 588 then 0xb1296af1a9710ebf251c9f58b7c437ffdd1 else 0) else (if j = 589 then 0xb86a0ad9b16c167fbc8ea8d837607affd8c else 0)))) else (if j < 592 then (if j < 591 then (if j = 590 then 0xb86a8aeda36e14efd0a3aed9372858ffd93 else 0) else (if j = 591 then 0xb7eaeb2d9d6c916f9ce4ae58d74c35ffdb4 else 0)) else (if j < 593 then (if j = 592 then 0xb5697b05b469d7ce70c8a39a671c76ffd93 else 0) else (if j < 594 then (if j = 593 then 0xb2a9fb29a476d09f70cda0d857783dffdde else 0) else (if j = 594 then 0xb62a1ad9af62166e750ca81a576071ffd74 else 0))))) else (if j < 643 then (if j < 597 then (if j < 596 then (if j = 595 then 0xbaaacb0d9f67571f58b6b299a71072ffd6a else 0) else (if j = 596 then 0xbc2b7b199c68940ffcb8b81857047df6d85 else 0)) else (if j < 598 then (if j = 597 then 0xba6c3b21966015af0d00b319f7245dffd72 else 0) else (if j < 642 then (if j = 598 then 0xc0ed3b4d8658d5ff7904c058c73482ffd27 else 0) else (if j = 642 then 0x425002c4e4c8921853ff39d7ee39a5662e6 else 0)))) else (if j < 708 then (if j < 644 then (if j = 643 then 0x430ff288e5c2d39883ff3c193e69da65e89 else 0) else (if j < 707 then (if j = 644 then 0x44cfe308edbed2e84bff36592e21d8662b3 else 0) else (if j = 707 then 0x44cf418d14cb9487ffff40d60e958a6a2dd else 0))) else (if j < 709 then (if j = 708 then 0x484d51ed0bbf94e85fff39181e99fa6a66c else 0) else (if j < 710 then (if j = 709 then 0x478d1130f7c7d6b87bff3fd77e7db26fa93 else 0) else (if j = 710 then 0x38c5825121bed5c863c42615cffe1f65e70 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 542 then (if j < 474 then (if j < 468 then (if j < 387 then (if j < 378 then (if j = 345 then 0x8004f68e87a2574a5d3157e61a9801ff19a else 0) else (if j < 386 then (if j = 378 then 0x803a26126859e51a9dac6b1599a801b37b9 else 0) else (if j = 386 then 0x8003f5be0e7c57dc45fc3ee6690001dfedd else 0))) else (if j < 388 then (if j = 387 then 0x800176362d8d142bedcb3ba7195801de6d0 else 0) else (if j < 467 then (if j = 388 then 0x800565ddcc7b192d0df53ee5c8e801e3adc else 0) else (if j = 467 then 0x80022611e27c972c4e1a3ce5f90401e12e5 else 0)))) else (if j < 471 then (if j < 469 then (if j = 468 then 0x80015605f38956fc0dec3d66494001dfed5 else 0) else (if j < 470 then (if j = 469 then 0x800016722b8e11db95f53aa6e9640ddbad3 else 0) else (if j = 470 then 0x8001d5e22a7e948bce1e3be6d91001deee2 else 0))) else (if j < 472 then (if j = 471 then 0x800115ce508f92eb71ea3ba7b95801dc6ce else 0) else (if j < 473 then (if j = 472 then 0x8003f645ec8594ccf5dc3a66592001e52d2 else 0) else (if j = 473 then 0x80049531ed7c9a2c860b406608e801e1edb else 0))))) else (if j < 532 then (if j < 477 then (if j < 475 then (if j = 474 then 0x800315e22891d42c39c03ba7195801e1ac3 else 0) else (if j < 476 then (if j = 475 then 0x8004051e2485574c06013ea6d91401e12ce else 0) else (if j = 476 then 0x800015a6138a547be6123b26d93001df6dd else 0))) else (if j < 507 then (if j = 477 then 0x803ccffd2a779568319de1156730ad70ae1 else 0) else (if j < 531 then (if j = 507 then 0x803975cfff3ed6961a9673ae079d993f6d8 else 0) else (if j = 531 then 0x803ff13a2cf7e918490680d74e2b0629957 else 0)))) else (if j < 535 then (if j < 533 then (if j = 532 then 0x803ff2b17cfa2c46f16f7f57ae16f72cd57 else 0) else (if j < 534 then (if j = 533 then 0x803ff105c0fbaa28655682978e1b1a22d55 else 0) else (if j = 534 then 0x803ff2a9d1f6e717a5527b96ee8eed2cd65 else 0))) else (if j < 539 then (if j < 536 then (if j = 535 then 0x803ff3e1b7f82666956676172e92aa3c179 else 0) else (if j = 536 then 0x803fa1499effea77b17f8d17ad3b960b143 else 0)) else (if j < 540 then (if j = 539 then 0x803966e92fffe3c50998581a8ee0f4989ef else 0) else (if j = 540 then 0x803a263182ffe334dd8858d91f20fa9160b else 0)))))) else (if j < 555 then (if j < 548 then (if j < 545 then (if j < 543 then (if j = 542 then 0x8037c5f97cffe4b4e9815b1a6e8cd198e1c else 0) else (if j < 544 then (if j = 543 then 0x803ff460e8f5ac76fda37c180e36f929561 else 0) else (if j = 544 then 0x803ff2e51dfbeeb8114c86586d8b5614953 else 0))) else (if j < 546 then (if j = 545 then 0x803ff4f08cfaee65e5e97c58addee83015b else 0) else (if j < 547 then (if j = 546 then 0x803ff4495ff7eac7752878d7fe4ad72e579 else 0) else (if j = 547 then 0x803ff54124f6a99595b376177e72b33a973 else 0)))) else (if j < 551 then (if j < 549 then (if j = 548 then 0x803ff70476f62a24762e74583e3aa33fd71 else 0) else (if j < 550 then (if j = 549 then 0x803ff41cf6fcac0621c77ad85e02c837565 else 0) else (if j = 550 then 0x803ff3b929fba876f1b77a17ae5ed931566 else 0))) else (if j < 552 then (if j = 551 then 0x803ff60533f66456559a70574eca963cd8d else 0) else (if j < 553 then (if j = 552 then 0x803ff7488af128558df67157ee96a63a582 else 0) else (if j = 553 then 0x803ff7f06df5a4b5522170580e82963e986 else 0))))) else (if j < 759 then (if j < 744 then (if j < 558 then (if j = 555 then 0x803a7581cfffe215d9395798cf44fe89a28 else 0) else (if j < 632 then (if j = 558 then 0x8038f519b8ffe45569625bd97ec4e38f231 else 0) else (if j = 632 then 0x8002754a4dc00019aaf4726c8a2465e10fe else 0))) else (if j < 757 then (if j = 744 then 0x80001910e880611373df5757cad9b4df951 else 0) else (if j < 758 then (if j = 757 then 0x8000187d6097e004caeb60d91aa1c7ce152 else 0) else (if j = 758 then 0x800018e4ec87df5423b858d86ae5b1e013f else 0)))) else (if j < 769 then (if j < 766 then (if j = 759 then 0x800018755e85df651b2d60d93a5debd0136 else 0) else (if j < 767 then (if j = 766 then 0x800044b6207b622e35194260d9d9c7ffcaa else 0) else (if j = 767 then 0x80001541ff8363fd4117446069ddcef40d2 else 0))) else (if j < 781 then (if j < 779 then (if j = 769 then 0x8000169d39cc9ea871e35ca209bdb88ca1b else 0) else (if j = 779 then 0x800014d22b8460ee5cec3f6109f9c5fe8b1 else 0)) else (if j < 782 then (if j = 781 then 0x800015c5f78a233ccd0a4520d9e5d5f08cd else 0) else (if j = 782 then 0x80001609dd95247c090546e099fddde5ce9 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 276 oHint uHint (276+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 276 oHint uHint (276+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 276 oHint uHint (276+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 276 oHint uHint (276+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 276 oHint uHint (276+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 276 oHint uHint (276+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 276 oHint uHint (276+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 276 oHint uHint (276+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 276 oHint uHint (276+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 276 oHint uHint (276+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 276 oHint uHint (276+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 276 oHint uHint (276+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 276 oHint uHint (276+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 276 oHint uHint (276+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 276 oHint uHint (276+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 276 oHint uHint (276+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 276 oHint uHint (276+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 276 oHint uHint (276+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 276 oHint uHint (276+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 276 oHint uHint (276+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 276 oHint uHint (276+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 276 oHint uHint (276+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 276 oHint uHint (276+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 276 oHint uHint (276+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 276 oHint uHint (276+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 276 oHint uHint (276+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 276 oHint uHint (276+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 276 oHint uHint (276+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 276 oHint uHint (276+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 276 oHint uHint (276+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 276 oHint uHint (276+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 276 oHint uHint (276+k)) 496 11 := by
  decide +kernel


theorem checked : Rows 276 277 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 pass240)))) (append_segment (append_segment (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304)) (append_segment (append_segment pass320 pass336) (append_segment pass352 pass368))) (append_segment (append_segment (append_segment pass384 pass400) (append_segment pass416 pass432)) (append_segment (append_segment pass448 pass464) (append_segment pass480 pass496)))))

end Row276

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
