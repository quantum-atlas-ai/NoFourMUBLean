import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row275

private def oHint (j : Nat) : Nat := (if j < 588 then (if j < 515 then (if j < 511 then (if j < 508 then (if j < 461 then (if j = 460 then 0x80b33568b4a1d69ffdfe8549de2e40775a7 else 0) else (if j = 461 then 0x7b32f5c486a816effdf77c8b7e5e207d5ad else 0)) else (if j < 509 then (if j = 508 then 0x8172f5d4a9a1d53ffe037f4a8e06377ddac else 0) else (if j = 509 then 0x7db2c57c8b9f16fffe2682cb9db22e775c7 else 0))) else (if j < 513 then (if j < 512 then (if j = 511 then 0xb92b9b399973ceeffcd9b056871c88ee5cf else 0) else (if j = 512 then 0xbb6d5be983730c8ffcecae55a74821ff5fc else 0)) else (if j < 514 then (if j = 513 then 0xbdec4b55906dd13ffccdb796271493f399a else 0) else (if j = 514 then 0xc16d4b817f6a52effcc9c115c6e0beec979 else 0)))) else (if j < 519 then (if j < 517 then (if j < 516 then (if j = 515 then 0xbf6d9b697a6b912ffceac59597009be6d9b else 0) else (if j = 516 then 0xbfae2bc17768d02fd8f9ba96372c36ffdb1 else 0)) else (if j < 518 then (if j = 517 then 0xbd6d5b717b6f918ffcd0c19706bc6ced9b9 else 0) else (if j = 518 then 0xbceddbad7a704faffcddbb9646dc56f05de else 0))) else (if j < 585 then (if j < 584 then (if j = 519 then 0xc0ee1b556a68d2fffceece9596dcd4dc572 else 0) else (if j = 584 then 0xa96889f5b3828edffcd49c185778d3db9ee else 0)) else (if j < 586 then (if j = 585 then 0xb56aaaada874d27ffcafa417874c8bf79bc else 0) else (if j < 587 then (if j = 586 then 0xb4eaaaed9d79ce4ffcd8a917a73077f2dd5 else 0) else (if j = 587 then 0xa9a85a419f88083ffd289b19174cc2de9f4 else 0)))))) else (if j < 597 then (if j < 592 then (if j < 590 then (if j < 589 then (if j = 588 then 0xb5ebfb7d84794bdfecfaa617175826ffdfb else 0) else (if j = 589 then 0xba2b5b219c72551ffc80ac9746ec9ef71a7 else 0)) else (if j < 591 then (if j = 590 then 0xb9abeb298d74d39ffc99b31856b478f69b2 else 0) else (if j = 591 then 0xba2ceb897d74cfbffccfb3d776e43bfa1dd else 0))) else (if j < 594 then (if j < 593 then (if j = 592 then 0xba2b9b7d996f160f2c9ea958f69c7affdad else 0) else (if j = 593 then 0xb72c1ba9867cce7ffcb1a69736f43bfedff else 0)) else (if j < 595 then (if j = 594 then 0xbaec6b518d69143f28e9ae5896fc6effd92 else 0) else (if j < 596 then (if j = 595 then 0xbfaceb81806d552ffc97ba5816887efd583 else 0) else (if j = 596 then 0xbc2cab498870131ffcb3ba9766a49debdac else 0))))) else (if j < 643 then (if j < 641 then (if j < 598 then (if j = 597 then 0xbf6edba96f6713afc0ddba97f6b853ffd96 else 0) else (if j = 598 then 0xc52f7bc56160140ffcedc796d6d48afbd48 else 0)) else (if j < 642 then (if j = 641 then 0x4610e2a8ebc013f86bff3f58ee11d35debc else 0) else (if j = 642 then 0x47508320eebd132847ff3898bde5c7616e1 else 0))) else (if j < 707 then (if j < 644 then (if j = 643 then 0x4810d2f4f4b7d4885bff3b19fe09f75f295 else 0) else (if j = 644 then 0x49908364f9b453e82bff34d9edd5ed622b9 else 0)) else (if j < 708 then (if j = 707 then 0x49cfd2011ac01567f7ff3f96fe3dab65ad6 else 0) else (if j < 709 then (if j = 708 then 0x4d0e726d18b515982bff3718ee3a0964a81 else 0) else (if j = 709 then 0x4c4df1b502bc57685bff3e184e1dd368a9e else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 533 then (if j < 470 then (if j < 387 then (if j < 378 then (if j < 345 then (if j = 295 then 0x80001b7d836f709515929c98371996816ab else 0) else (if j = 345 then 0x8000166e98a2162a953058e7b9e469e41ad else 0)) else (if j < 384 then (if j = 378 then 0x803e563a5556641b799a77d5897c01aefa2 else 0) else (if j < 386 then (if j = 384 then 0x800015cde976d9ac720f40e768483ed1eec else 0) else (if j = 386 then 0x800015821476972cca083c68584c2dd66ee else 0)))) else (if j < 467 then (if j < 388 then (if j = 387 then 0x800016363288142c09d63ea848a857ccecc else 0) else (if j = 388 then 0x8000158dc874d84dedfe3968083413df6fa else 0)) else (if j < 468 then (if j = 467 then 0x800015fde577970c92253e2778484ad1eeb else 0) else (if j < 469 then (if j = 468 then 0x80001605f584972c25f740e7788857ce6d2 else 0) else (if j = 469 then 0x8000167e2f89125b8a004027c8ac76c6ec7 else 0))))) else (if j < 475 then (if j < 472 then (if j < 471 then (if j = 470 then 0x800015ce3179945c062a3da8485852ce6e4 else 0) else (if j = 471 then 0x800015ca558a52fb85f83f68d8a45fc9ac6 else 0)) else (if j < 473 then (if j = 472 then 0x8000161ded8093ed89e437e8386c32db2e1 else 0) else (if j < 474 then (if j = 473 then 0x800014d9ef76999d2e183ce8083020db6f1 else 0) else (if j = 474 then 0x800015c62f8d938c91c83b68a8b043d4ac6 else 0)))) else (if j < 477 then (if j < 476 then (if j = 475 then 0x800014d62d80168c860e3c68b86032d72dc else 0) else (if j = 476 then 0x800015b6178514fbda1c40a7b87c66cc2cd else 0)) else (if j < 531 then (if j = 477 then 0x803d0ffd0d8214e83998ec56d6410f50ef8 else 0) else (if j < 532 then (if j = 531 then 0x803f313e0ff42ae88d0383d81d9f67005a4 else 0) else (if j = 532 then 0x803fb2a161f7ae073d6a82d85d9361005a6 else 0)))))) else (if j < 553 then (if j < 547 then (if j < 536 then (if j < 535 then (if j = 533 then 0x803db16da9f22b68955a8558ad4766005aa else 0) else (if j = 535 then 0x803ff3b59cf6e896dd5d7997ce33170f5be else 0)) else (if j < 544 then (if j = 536 then 0x803da1ad90f4eb87f97e8b980d278d0057b else 0) else (if j < 546 then (if j = 544 then 0x803c636d20ec2e68455c87999caf72005a6 else 0) else (if j = 546 then 0x803ff42942f5acc7bd227c98add746011c3 else 0)))) else (if j < 549 then (if j < 548 then (if j = 547 then 0x803ff52908f46b85ddad79d82df7260bdbf else 0) else (if j = 548 then 0x803ff70059f3abf4b62a7818ddb71710dbf else 0)) else (if j < 550 then (if j = 549 then 0x803ff400d9fb6dd665c27e18ed9b2f0b9af else 0) else (if j < 551 then (if j = 550 then 0x803ff3990cfa2ab731af7d983df34403db3 else 0) else (if j = 551 then 0x803ff5e117f466a6999173d7fe5f080edd4 else 0))))) else (if j < 764 then (if j < 632 then (if j < 574 then (if j = 553 then 0x803ff7dc50f326b58e1c73d89e1b02125cd else 0) else (if j = 574 then 0x803a0a5e355b60946a9e44e887bcc8ffda9 else 0)) else (if j < 744 then (if j = 632 then 0x800015564eb882892708792c29a0d6c3111 else 0) else (if j < 758 then (if j = 744 then 0x80001918f38021838bc65b19b9e615bc989 else 0) else (if j = 758 then 0x800018f0f9875fb43f9d5cda49ee11bbd7e else 0)))) else (if j < 769 then (if j < 766 then (if j = 764 then 0x800018ae43775f5855ad6562a882a057622 else 0) else (if j < 767 then (if j = 766 then 0x8000151a247c621d8d2347a1893214da4fe else 0) else (if j = 767 then 0x800015a2098463fc911d4a21393a1ace920 else 0))) else (if j < 777 then (if j = 769 then 0x800016d55ec31f5845da626278f2645da40 else 0) else (if j < 779 then (if j = 777 then 0x8000163ada8d9e18f14a62e3888ed150a05 else 0) else (if j = 779 then 0x800015323385210db8f044e1c9560fd9903 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 275 oHint uHint (275+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 275 oHint uHint (275+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 275 oHint uHint (275+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 275 oHint uHint (275+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 275 oHint uHint (275+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 275 oHint uHint (275+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 275 oHint uHint (275+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 275 oHint uHint (275+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 275 oHint uHint (275+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 275 oHint uHint (275+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 275 oHint uHint (275+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 275 oHint uHint (275+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 275 oHint uHint (275+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 275 oHint uHint (275+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 275 oHint uHint (275+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 275 oHint uHint (275+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 275 oHint uHint (275+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 275 oHint uHint (275+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 275 oHint uHint (275+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 275 oHint uHint (275+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 275 oHint uHint (275+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 275 oHint uHint (275+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 275 oHint uHint (275+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 275 oHint uHint (275+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 275 oHint uHint (275+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 275 oHint uHint (275+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 275 oHint uHint (275+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 275 oHint uHint (275+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 275 oHint uHint (275+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 275 oHint uHint (275+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 275 oHint uHint (275+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 275 oHint uHint (275+k)) 496 12 := by
  decide +kernel


theorem checked : Rows 275 276 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 pass240)))) (append_segment (append_segment (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304)) (append_segment (append_segment pass320 pass336) (append_segment pass352 pass368))) (append_segment (append_segment (append_segment pass384 pass400) (append_segment pass416 pass432)) (append_segment (append_segment pass448 pass464) (append_segment pass480 pass496)))))

end Row275

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
