import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row282

private def oHint (j : Nat) : Nat := (if j < 588 then (if j < 513 then (if j < 465 then (if j < 461 then (if j < 460 then (if j = 458 then 0x79334524809f576ffe3d7b082eb60579dfb else 0) else (if j = 460 then 0x7f334528a09a586ffe2185864ed2366f1e2 else 0)) else (if j < 463 then (if j = 461 then 0x78b345806ea1d87ffe1f7e87cf0a16721ec else 0) else (if j < 464 then (if j = 463 then 0x7f72d5c8a59f959ffe0c8186aef2486f5d1 else 0) else (if j = 464 then 0x7cf2e4d0a39a582ffe3984077e8e24719ef else 0)))) else (if j < 509 then (if j < 508 then (if j = 465 then 0x7b72f550859cd73ffe3a85075eb64168de8 else 0) else (if j = 508 then 0x7ef31590959a570ffe288006eeaa2a741f0 else 0)) else (if j < 510 then (if j = 509 then 0x7af30528769758bffe518347ee5e226de07 else 0) else (if j < 511 then (if j = 510 then 0x723696a863af54cffde67c841fd5dd7362e else 0) else (if j = 511 then 0xc82d3d1d896d8cff0ce4b513f65cafffda5 else 0))))) else (if j < 518 then (if j < 515 then (if j < 514 then (if j = 513 then 0xcaeccd058e658f2ebcf7b914b658d1ffd6a else 0) else (if j = 514 then 0xd32e3d65855f0f8f04ecc4541608f2ffd3b else 0)) else (if j < 516 then (if j = 515 then 0xd4701d8d68618d8f88f3ce126630b1ffd63 else 0) else (if j < 517 then (if j = 516 then 0xc6eecd496965cffe2d21ba9446a48fffd97 else 0) else (if j = 517 then 0xcd2f6d496767cf9f44dbc7d475f08effd8e else 0)))) else (if j < 585 then (if j < 519 then (if j = 518 then 0xcab01d99636c0e3eece6c093462c7fffdbd else 0) else (if j < 584 then (if j = 519 then 0xdaf10d996059ce3ffcf0db5255f4e6f9d23 else 0) else (if j = 584 then 0xbd6a7c15a27a4b2ffcbaa455c67cd7f9db5 else 0))) else (if j < 586 then (if j = 585 then 0xc06abc61a56c90de80e1a616b678d7ffd87 else 0) else (if j < 587 then (if j = 586 then 0xc1ebcca58e72cd3f0ce3ae559668a8ffdab else 0) else (if j = 587 then 0xbaaa9c41878285affd01a495f67cc1f6dd1 else 0)))))) else (if j < 633 then (if j < 593 then (if j < 590 then (if j < 589 then (if j = 588 then 0xbdad2d0d6e768c9e9103abd486c077ffddf else 0) else (if j = 589 then 0xc5ab1cb1a76912ce78bead16c60cefffd6f else 0)) else (if j < 591 then (if j = 590 then 0xc4ac5cad8d6c127eb4c0b4d755e0bbffd85 else 0) else (if j < 592 then (if j = 591 then 0xc32e0d156d700fcea8e5b695763c80ffdbe else 0) else (if j = 592 then 0xc02afcb1a668d58d60d8a698a5e8d5ffd8c else 0)))) else (if j < 596 then (if j < 594 then (if j = 593 then 0xbd2c8cfd8278cfce44cca755b64c91ffde1 else 0) else (if j < 595 then (if j = 594 then 0xc1ac4cc18d63539d851aad57b660c5ffd73 else 0) else (if j = 595 then 0xc82c7cd58f6453ce58d8b897b5c8d9ffd59 else 0))) else (if j < 597 then (if j = 596 then 0xccae1d21856710df10c4be5595c0c6ffd78 else 0) else (if j < 598 then (if j = 597 then 0xc56ecd157462537dd110b6d70628afffd7b else 0) else (if j = 598 then 0xceef3d4d6f57523e5527c4560638e0ffd21 else 0))))) else (if j < 642 then (if j < 636 then (if j < 634 then (if j = 633 then 0x4a21f614a1ed96f84ab57194fb005570fff else 0) else (if j = 634 then 0x47dff58cd8f31497d2cd71152b1c3577bff else 0)) else (if j < 637 then (if j = 636 then 0x434f91d108bc95f87bff3d94cec5af692cd else 0) else (if j < 641 then (if j = 637 then 0x450fb1f90eb556b877ff3b95def5ca6969d else 0) else (if j = 641 then 0x450e0158f1b8d848f3ff3ed5beedca6a691 else 0)))) else (if j < 707 then (if j < 643 then (if j = 642 then 0x464d71ecf3b49778c7ff3715eea9ba706b4 else 0) else (if j < 644 then (if j = 643 then 0x464d91acf1b19898f3ff38d6cf11df6ce72 else 0) else (if j = 644 then 0x484cf244f5ac97f8c3ff31d6fec1d073293 else 0))) else (if j < 708 then (if j = 707 then 0x484c908924ba19e873ff3f53df19a171aae else 0) else (if j < 709 then (if j = 708 then 0x4bca10fd0db059f8dfff33552f81df76262 else 0) else (if j = 709 then 0x4a4a90350bb65ba8f7ff3d94ef29bc73280 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 440 then (if j < 303 then (if j < 296 then (if j < 293 then (if j < 289 then (if j = 286 then 0x803ffc497a9b646451af5817a95948bda93 else 0) else (if j = 289 then 0x803ffbd98e9e2095a59655d829ad70b5679 else 0)) else (if j < 294 then (if j = 293 then 0x80001ba9456266e5de63be9646427c46678 else 0) else (if j < 295 then (if j = 294 then 0x80001bd98b672c442215bd56164e6749689 else 0) else (if j = 295 then 0x80001be96966b0d4e5b9bc55b642644ae97 else 0)))) else (if j < 299 then (if j < 297 then (if j = 296 then 0x80001b9daa6e3253d996b9557666604be9e else 0) else (if j < 298 then (if j = 297 then 0x80001ae1b77bf124b55fb39676be4d53a83 else 0) else (if j = 298 then 0x80001a8d8d78ea35e1d0b31706ca6550e6a else 0))) else (if j < 301 then (if j = 299 then 0x80001ae59969e486123bb917068a704ba69 else 0) else (if j < 302 then (if j = 301 then 0x80001b159066aa252a23b81666727749a7f else 0) else (if j = 302 then 0x80001b71765920e636b0be96863e864526e else 0))))) else (if j < 363 then (if j < 334 then (if j < 304 then (if j = 303 then 0x80001c017a4eeab55248bfd5c61e7a4568b else 0) else (if j < 332 then (if j = 304 then 0x80001b19c9662e0521adb89646825c4e286 else 0) else (if j = 332 then 0x80001b559460ac1621c8bb966666604d27e else 0))) else (if j < 335 then (if j = 334 then 0x80001aa19b60aa56d5deb656c68a6f4ce75 else 0) else (if j < 360 then (if j = 335 then 0x80001ab189611d180276bbd746767e48e5a else 0) else (if j = 360 then 0x803ff77f2d5317bc2d129990e865646975b else 0)))) else (if j < 398 then (if j < 366 then (if j = 363 then 0x803ff5ab0c579d4cd9139e1208793c68f5c else 0) else (if j < 378 then (if j = 366 then 0x803ff76efa435b4c8939955238555f61780 else 0) else (if j = 378 then 0x803ff66a584d210c11bb9812c8d5087a344 else 0))) else (if j < 399 then (if j = 398 then 0x803ecf9503a412b7299dffd5e55603202c8 else 0) else (if j < 401 then (if j = 399 then 0x803e0ff14b8015e7a57cffd5c58de5262c0 else 0) else (if j = 401 then 0x803beffd69629a28695cf59745e5bb2f6bc else 0)))))) else (if j < 536 then (if j < 482 then (if j < 479 then (if j < 477 then (if j = 440 then 0x800017f5399adfaa21db715ee98a65a90e5 else 0) else (if j < 478 then (if j = 477 then 0x803f0ffcfc8f5417f994fb96e579e826ebd else 0) else (if j = 478 then 0x803e6fdd028c574715a6ffd6b585e522ec0 else 0))) else (if j < 480 then (if j = 479 then 0x803ecffd059511084d90fd565575e51f6e1 else 0) else (if j < 481 then (if j = 480 then 0x803d0ffcf48419782d66f917c595d2246d1 else 0) else (if j = 481 then 0x803fdf84cfabd2c6d1cbffd6a549fb1eecc else 0)))) else (if j < 531 then (if j < 484 then (if j = 482 then 0x803eeffcaf9357b7a9abfad82579d9232ca else 0) else (if j < 486 then (if j = 484 then 0x803d9ffd09815418819df4d7c5b5ca29ecb else 0) else (if j = 486 then 0x803fffc4e4a14f87d1c4fa572559e225ed2 else 0))) else (if j < 533 then (if j = 531 then 0x8038129600d0aa08b15194583c5f66005b3 else 0) else (if j < 535 then (if j = 533 then 0x803792a9b6d12aa8a98993d88c3368005b7 else 0) else (if j = 535 then 0x80398425aed5e8d779898f978cdf50005c3 else 0))))) else (if j < 569 then (if j < 548 then (if j < 544 then (if j = 536 then 0x803dc19d7ceb2dc8218d8f97ad477200586 else 0) else (if j < 546 then (if j = 544 then 0x8038b3e140d3ed98798492195c1b69005b2 else 0) else (if j = 546 then 0x803804c96ecf6b281d6a9018dc5b54005c9 else 0))) else (if j < 551 then (if j = 548 then 0x8039b6b8bbd2ab45d6228dd86c6f58005c9 else 0) else (if j < 553 then (if j = 551 then 0x803905d14dd2278749af8b97cce348005d4 else 0) else (if j = 553 then 0x803a474cabd527e66a1689d81cdb4b005d2 else 0)))) else (if j < 744 then (if j < 574 then (if j = 569 then 0x803ffacde35cda85d6d55e6917398fbe599 else 0) else (if j < 632 then (if j = 574 then 0x803ffaa24351df341ed15828374968ce9a1 else 0) else (if j = 632 then 0x800016e22aacca37cad797a799c97177d68 else 0))) else (if j < 758 then (if j = 744 then 0x80001989038620234fa77994da468a839b4 else 0) else (if j < 777 then (if j = 758 then 0x80001975088c1e93f77f7b156a4a85821ae else 0) else (if j = 777 then 0x800016aaf380a01881466ca188df52301ec else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 282 oHint uHint (282+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 282 oHint uHint (282+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 282 oHint uHint (282+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 282 oHint uHint (282+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 282 oHint uHint (282+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 282 oHint uHint (282+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 282 oHint uHint (282+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 282 oHint uHint (282+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 282 oHint uHint (282+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 282 oHint uHint (282+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 282 oHint uHint (282+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 282 oHint uHint (282+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 282 oHint uHint (282+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 282 oHint uHint (282+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 282 oHint uHint (282+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 282 oHint uHint (282+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 282 oHint uHint (282+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 282 oHint uHint (282+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 282 oHint uHint (282+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 282 oHint uHint (282+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 282 oHint uHint (282+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 282 oHint uHint (282+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 282 oHint uHint (282+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 282 oHint uHint (282+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 282 oHint uHint (282+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 282 oHint uHint (282+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 282 oHint uHint (282+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 282 oHint uHint (282+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 282 oHint uHint (282+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 282 oHint uHint (282+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 282 oHint uHint (282+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 282 oHint uHint (282+k)) 496 5 := by
  decide +kernel


theorem checked : Rows 282 283 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 pass240)))) (append_segment (append_segment (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304)) (append_segment (append_segment pass320 pass336) (append_segment pass352 pass368))) (append_segment (append_segment (append_segment pass384 pass400) (append_segment pass416 pass432)) (append_segment (append_segment pass448 pass464) (append_segment pass480 pass496)))))

end Row282

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
