import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row272

private def oHint (j : Nat) : Nat := (if j < 588 then (if j < 514 then (if j < 508 then (if j < 463 then (if j < 461 then (if j = 460 then 0x7c33b4fcbea7557ffe0b88074e45e17322d else 0) else (if j = 461 then 0x76f3656490add5bffe017f88fe75c878a2b else 0)) else (if j < 465 then (if j = 463 then 0x7d3385b0c1ab525ffdfe85c7ae62017220e else 0) else (if j = 465 then 0x78b3952ca4aa13cffe2888083e3dde6d23c else 0))) else (if j < 511 then (if j < 509 then (if j = 508 then 0x7d337578b2a753fffe0f8247fe21df78e2d else 0) else (if j = 509 then 0x7933451495a515affe3384890de1bf74257 else 0)) else (if j < 512 then (if j = 511 then 0xb92c2b61a56c502ffcccafd7373488fe583 else 0) else (if j < 513 then (if j = 512 then 0xb42bbb85a26c8feef50ba698176465ffda8 else 0) else (if j = 513 then 0xbcecbb71a066532fccc3b716f72c9affd55 else 0))))) else (if j < 519 then (if j < 516 then (if j < 515 then (if j = 514 then 0xc22e1bb98e61949ffcb3c2d666e8b6fad39 else 0) else (if j = 515 then 0xbeadfb758e63533ffcd2c4d6a7009ff315b else 0)) else (if j < 517 then (if j = 516 then 0xb86cdb699a63136f0106b358674873ffd6c else 0) else (if j < 518 then (if j = 517 then 0xbc2dab798f68535ffcbabf9816d471fb173 else 0) else (if j = 518 then 0xbb2ddba19168915ffcccb8d7b6ec63fdd90 else 0)))) else (if j < 585 then (if j < 584 then (if j = 519 then 0xc12eab7d7d5f950ffcd5cf9696d4cce813c else 0) else (if j = 584 then 0xaa694a39b67dcf0ffcd19bd847a8c6ec9af else 0)) else (if j < 586 then (if j = 585 then 0xb22aaac1b56ed45f4cc4a1987780a0ffd78 else 0) else (if j < 587 then (if j = 586 then 0xb32aeb09a9734fefa0dca698576481ffd8c else 0) else (if j = 587 then 0xaa690a85a182883ffd2a9a991788b5f09af else 0)))))) else (if j < 598 then (if j < 593 then (if j < 590 then (if j < 589 then (if j = 588 then 0xaeaa8b31a1728f6ead229ed9178c69ffdaa else 0) else (if j = 589 then 0xb72b9b31aa6d169f808aaa58072ca7ffd6b else 0)) else (if j < 591 then (if j = 590 then 0xb66c1b2d9b6f95af9897af9926fc83ffd74 else 0) else (if j < 592 then (if j = 591 then 0xb4ac3b55976e923f58dbad99072063ffd93 else 0) else (if j = 592 then 0xb3ab0b5da86b977e20d0a4da46e8aaffd6a else 0)))) else (if j < 595 then (if j < 594 then (if j = 593 then 0xafeadb719c76113e9cef9f9937387affdab else 0) else (if j = 594 then 0xb46bab29a56416be4900a99a07349effd54 else 0)) else (if j < 596 then (if j = 595 then 0xb9ac7b61956857af38a5b4d956d898ffd4f else 0) else (if j < 597 then (if j = 596 then 0xbbed5b71956954cffc9bba1816c497fa969 else 0) else (if j = 597 then 0xb7edbb619062167ee0edb3d9d6ec86ffd57 else 0))))) else (if j < 644 then (if j < 641 then (if j < 637 then (if j = 598 then 0xc06f0bad7e5896df64ecc3d866f0a3ffd11 else 0) else (if j = 637 then 0x4692b32123c3d1b773ff46d75de5c44db0f else 0)) else (if j < 642 then (if j = 641 then 0x4691029502c99307d3ff4ad73dd9bf4d70c else 0) else (if j < 643 then (if j = 642 then 0x4790830504c79257a7ff43172db1ba51f28 else 0) else (if j = 643 then 0x4850a2d10bc093e7c7ff46982dd5f14dadc else 0)))) else (if j < 708 then (if j < 707 then (if j = 644 then 0x4990433d0fbdd35797ff3f583da9ea51ef9 else 0) else (if j = 707 then 0x4a8fe1f12ec914b75fff49956e01a057f19 else 0)) else (if j < 709 then (if j = 708 then 0x4d4e12392cbd95779fff4316ee0e10526c0 else 0) else (if j < 710 then (if j = 709 then 0x4ccdc18918c59707c3ff4a164dedd256ee1 else 0) else (if j = 710 then 0x3a83f1e523c19647abfb2a130ffe324b6e0 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 534 then (if j < 471 then (if j < 386 then (if j < 345 then (if j < 296 then (if j = 295 then 0x80001b958d7231e4cd789215e810f496f07 else 0) else (if j < 303 then (if j = 296 then 0x80001b45c179b294115e9015b82cf696f0a else 0) else (if j = 303 then 0x80001ba1995bac35420296d677cd108defe else 0))) else (if j < 378 then (if j = 345 then 0x8000168a96a616ea950c59659a9c0afc19f else 0) else (if j < 384 then (if j = 378 then 0x803846664b5ca3fa99bc6b5719d401bbf73 else 0) else (if j = 384 then 0x8002b5e1e0789a2c460a3ee618e801e3ad8 else 0)))) else (if j < 467 then (if j < 387 then (if j = 386 then 0x800395b60978584c6a033d66a8e401e4ad3 else 0) else (if j < 388 then (if j = 387 then 0x8000f6362789948c0dd03aa7294401e0ecd else 0) else (if j = 388 then 0x8004f5d9c677598d35fa3ce618cc01e9ecd else 0))) else (if j < 469 then (if j < 468 then (if j = 467 then 0x8002060ddb7957ac66213ba618ec01e52de else 0) else (if j = 468 then 0x80010605eb86176c25f33c66592c01e2ed1 else 0)) else (if j < 470 then (if j = 469 then 0x8000167a258b126b99fc3ae6c94c14dbad3 else 0) else (if j = 470 then 0x800185de267ad50be6263ae6e8f801e1ae0 else 0))))) else (if j < 482 then (if j < 474 then (if j < 472 then (if j = 471 then 0x800065c64d8c534b85f23b27b94401dd6d1 else 0) else (if j < 473 then (if j = 472 then 0x80035645e481d52d1de138e6890401e9aca else 0) else (if j = 473 then 0x80042529e778da9ca6123ea648cc01e76ce else 0))) else (if j < 476 then (if j < 475 then (if j = 474 then 0x800235de238ed46c59c43aa7294801e46c0 else 0) else (if j = 475 then 0x800365122181d7bc1e093de6e8fc01e42cb else 0)) else (if j < 477 then (if j = 476 then 0x800015aa0d87151be61a3b66d9140be12d1 else 0) else (if j = 477 then 0x803e1ffd207855986595dbd547643673755 else 0)))) else (if j < 507 then (if j < 484 then (if j = 482 then 0x803dcffcd57c58e821acd99667701f71767 else 0) else (if j < 486 then (if j = 484 then 0x803ceffd2d69d568f1a2d49607a81b76363 else 0) else (if j = 486 then 0x803f9ffcfa8c4ff84dccdd94f750346df70 else 0))) else (if j < 532 then (if j < 531 then (if j = 507 then 0x803d7557ff3317f636c5742e97b1412ab72 else 0) else (if j = 531 then 0x803ff17618f9690851058354ae62a704a57 else 0)) else (if j < 533 then (if j = 532 then 0x803ff2f574fa6bc705698094fe4a860aa64 else 0) else (if j = 533 then 0x803fa161b4fb69d8655284550e3eae0065d else 0)))))) else (if j < 550 then (if j < 543 then (if j < 539 then (if j < 535 then (if j = 534 then 0x803ff2d9c4f82707ad4c7d942ec28407e71 else 0) else (if j < 536 then (if j = 535 then 0x803ff40dadf7e646ad6177d4aec2471b66d else 0) else (if j = 536 then 0x803df1cdcef767f7d16f8bd66d2b1f005fe else 0))) else (if j < 540 then (if j = 539 then 0x8039469147ffe3f511925ad95ef0df8c239 else 0) else (if j < 542 then (if j = 540 then 0x803a25d59affe364ed805b17ff30de85e59 else 0) else (if j = 542 then 0x8037d5ad91ffe4d4f17c5d597e9cbf8f657 else 0)))) else (if j < 546 then (if j < 544 then (if j = 543 then 0x803ff498e8f62bd709997c953e6a7a05e84 else 0) else (if j < 545 then (if j = 544 then 0x803e13712cf4ad0815518616ad6ad200648 else 0) else (if j = 545 then 0x803ff53c92f9ad95fddd7c15fe126510a75 else 0))) else (if j < 548 then (if j < 547 then (if j = 546 then 0x803ff47956f7aa7781287a157e7a690da7c else 0) else (if j = 547 then 0x803ff57922f62915b1ab76d4dea23f1a67c else 0)) else (if j < 549 then (if j = 548 then 0x803ff7487ff469649a207395ae6a2422a7f else 0) else (if j = 549 then 0x803ff460f6fb6b6639be7ad5de365419e62 else 0))))) else (if j < 744 then (if j < 553 then (if j < 551 then (if j = 550 then 0x803ff3f128fb282705ae7ad51e926710a6e else 0) else (if j < 552 then (if j = 551 then 0x803ff61d32f624266d927154cef62b1d28a else 0) else (if j = 552 then 0x803ff76891f0e7c5a9e971952ec22618ea0 else 0))) else (if j < 558 then (if j < 555 then (if j = 553 then 0x803ff8107af4241576136fd5aeaa1f23284 else 0) else (if j = 555 then 0x803aa531e9ffe225e53059579f5cdf7f275 else 0)) else (if j < 632 then (if j = 558 then 0x803924d5cdffe4656d5e5d988ed8ca86670 else 0) else (if j = 632 then 0x8000158641c0c258eafd7fea9a2caabc533 else 0)))) else (if j < 767 then (if j < 758 then (if j = 744 then 0x80001954f285210313c967157ac9e8af9c7 else 0) else (if j < 766 then (if j = 758 then 0x80001930f68bdf53c7a168960ad1e6ae9bc else 0) else (if j = 766 then 0x80001512217ea21d65284c9fc9c9e6d611d else 0))) else (if j < 777 then (if j < 769 then (if j = 767 then 0x800015920787640c6d1f4e1f99cdebcbd3f else 0) else (if j = 769 then 0x8000160d52d01de871f15de009f97f692eb else 0)) else (if j < 779 then (if j = 777 then 0x8000159ab69c5c2915735fa1c9460a592a0 else 0) else (if j = 779 then 0x8000151a3288612d94f0492029ede5d651e else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 272 oHint uHint (272+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 272 oHint uHint (272+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 272 oHint uHint (272+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 272 oHint uHint (272+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 272 oHint uHint (272+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 272 oHint uHint (272+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 272 oHint uHint (272+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 272 oHint uHint (272+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 272 oHint uHint (272+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 272 oHint uHint (272+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 272 oHint uHint (272+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 272 oHint uHint (272+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 272 oHint uHint (272+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 272 oHint uHint (272+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 272 oHint uHint (272+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 272 oHint uHint (272+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 272 oHint uHint (272+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 272 oHint uHint (272+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 272 oHint uHint (272+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 272 oHint uHint (272+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 272 oHint uHint (272+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 272 oHint uHint (272+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 272 oHint uHint (272+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 272 oHint uHint (272+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 272 oHint uHint (272+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 272 oHint uHint (272+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 272 oHint uHint (272+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 272 oHint uHint (272+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 272 oHint uHint (272+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 272 oHint uHint (272+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 272 oHint uHint (272+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 272 oHint uHint (272+k)) 496 15 := by
  decide +kernel


theorem checked : Rows 272 273 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 pass240)))) (append_segment (append_segment (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304)) (append_segment (append_segment pass320 pass336) (append_segment pass352 pass368))) (append_segment (append_segment (append_segment pass384 pass400) (append_segment pass416 pass432)) (append_segment (append_segment pass448 pass464) (append_segment pass480 pass496)))))

end Row272

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
