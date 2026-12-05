import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row209

private def oHint (j : Nat) : Nat := (if j < 502 then (if j < 494 then (if j < 490 then (if j < 488 then (if j = 487 then 0xbbd6fffd1d98196a0c8096d53471dbdd1f0 else 0) else (if j < 489 then (if j = 488 then 0xbc96dffd3893598a4866a0931479e7dcdde else 0) else (if j = 489 then 0xbe56effd08931aaad4619f1474a9bfdf9e0 else 0))) else (if j < 492 then (if j < 491 then (if j = 490 then 0xbc981ffd0d8b5c4a8474985464a9d0e0de6 else 0) else (if j = 491 then 0xc297bffcfb949b1b3c49a3138441c9e09ec else 0)) else (if j < 493 then (if j = 492 then 0xc6570ffd0391197afc7aad127441cfe25c7 else 0) else (if j = 493 then 0xc1d7fffd08865bcac885a412f495cee3dc8 else 0)))) else (if j < 498 then (if j < 496 then (if j < 495 then (if j = 494 then 0xc7985ffcd493d9eaf09ba294a3fdc8e41e0 else 0) else (if j = 495 then 0xc4194ffd0092195a90969e1483c5e1e15f2 else 0)) else (if j < 497 then (if j = 496 then 0xc1d84ffd078f5969f4bf9b54a42de7e25d7 else 0) else (if j = 497 then 0xc698cffd0d8b1a0ae085aa5213e9e6e39d2 else 0))) else (if j < 500 then (if j < 499 then (if j = 498 then 0xc5996ffcc787dd0b807ea2147459aee61e0 else 0) else (if j = 499 then 0xc5193ffcd1891bdaccaf9c95244dbfe75d8 else 0)) else (if j < 501 then (if j = 500 then 0xcbdacffcbd8cda9ba894a5944381c5e61f5 else 0) else (if j = 501 then 0xc55a3ffce1835c7b189aa1139421cfe69dd else 0))))) else (if j < 770 then (if j < 764 then (if j < 712 then (if j < 711 then (if j = 502 then 0xcb99fffccb879a7b0cc4a99393d5d3e81c4 else 0) else (if j = 711 then 0xc0c997fa79667ff5d47af2ed578e553543e else 0)) else (if j < 763 then (if j = 712 then 0xbb0797aed455bff5dc74e17258362b2f84c else 0) else (if j = 763 then 0xc40bb8b6ac58be46943effeaf6867430868 else 0))) else (if j < 768 then (if j < 765 then (if j = 764 then 0xc150d99a2760fa26dc97ffe59622754049a else 0) else (if j = 765 then 0xc3505a36c634fc26e065ffe735aa91378a4 else 0)) else (if j < 769 then (if j = 768 then 0xc389783ae653fff69c1bfbaf56fa5528054 else 0) else (if j = 769 then 0xc2ce98d9ed743cf630adffe746e2654145a else 0)))) else (if j < 774 then (if j < 772 then (if j < 771 then (if j = 770 then 0xc4cba896735d3f766862ffec97423f32c4a else 0) else (if j = 771 then 0xc38ba792b156bff65080eeaf6752533244b else 0)) else (if j < 773 then (if j = 772 then 0xc74d8806bc4cff06d86effeba67e812f456 else 0) else (if j = 773 then 0xc5cd2852c44ffe87283dffedb6ba4c2bc69 else 0))) else (if j < 776 then (if j < 775 then (if j = 774 then 0xc34987f70147bff6cc37f372c75a3524855 else 0) else (if j = 775 then 0xc78c87fa85607ff60c7bf5acc6d66c3784b else 0)) else (if j < 777 then (if j = 776 then 0xc4d078e65160bc06e87bffe90666583b481 else 0) else (if j = 777 then 0xc3d0d9a2ae4dfb271840ffe8f5b272374a6 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 477 then (if j < 359 then (if j < 304 then (if j < 294 then (if j < 271 then (if j < 269 then (if j = 224 then 0x8000198e578b63f615547e65fa46235e17d else 0) else (if j = 269 then 0x80001801b466188a4a94649c27e175afa8c else 0)) else (if j < 287 then (if j = 271 then 0x8000176189689bfa46a761dc180973afa90 else 0) else (if j < 289 then (if j = 287 then 0x800017557a7857babea2629bd7f171b1294 else 0) else (if j = 289 then 0x800016e1bf88d2daea7b675c27b97aaea8a else 0)))) else (if j < 297 then (if j < 295 then (if j = 294 then 0x803ff7995f898d0cf68cbf17e86e2445e30 else 0) else (if j = 295 then 0x803ff7790084551d7268c3d9087a0240a3e else 0)) else (if j < 301 then (if j = 297 then 0x803ff769448f90fcba6cc816e851fc44a4f else 0) else (if j < 303 then (if j = 301 then 0x803ff5a147890f5ddec7be17a8d61245e30 else 0) else (if j = 303 then 0x803ff6dd72780f3df68ab4d8e8f62043a34 else 0))))) else (if j < 337 then (if j < 313 then (if j < 310 then (if j = 304 then 0x803ff781a0724b5dae9cc116887e1244254 else 0) else (if j = 310 then 0x803ac6efcc5425e800cb487ff6d18d5f628 else 0)) else (if j < 315 then (if j = 313 then 0x803ac647bd5af0190c0169fb35ad7e5fa4a else 0) else (if j < 329 then (if j = 315 then 0x80384503de5ca3fcd0016a39f5d5955ee42 else 0) else (if j = 329 then 0x803eb51fc67188faf5df533ff5059059285 else 0)))) else (if j < 356 then (if j < 355 then (if j = 337 then 0x803ff6897e85445f8ea7c95647ca393ee55 else 0) else (if j = 355 then 0x800a55aa94919d8f8c0166a6998d819a9bd else 0)) else (if j < 357 then (if j = 356 then 0x80051656a38c9c2f4c01642799bd56a09bd else 0) else (if j < 358 then (if j = 357 then 0x8000c5f6b595599f880158696a4951a7599 else 0) else (if j = 358 then 0x8007056ec0869a8ffc236427f999689f5b5 else 0)))))) else (if j < 398 then (if j < 366 then (if j < 361 then (if j < 360 then (if j = 359 then 0x8000155aa08eddbf4c236167e9e952a5da9 else 0) else (if j = 360 then 0x800018469c8e165a21246fa8b98d319e5b1 else 0)) else (if j < 362 then (if j = 361 then 0x800018ea638e9579cd5972a759713f9e5b2 else 0) else (if j < 363 then (if j = 362 then 0x800017ee569a9949d13574a699cd2a9fdaf else 0) else (if j = 363 then 0x800017268c9499da4d2071e7b9c529a01ac else 0)))) else (if j < 373 then (if j < 372 then (if j = 366 then 0x80001856868b96fa692571a8097530a19ae else 0) else (if j = 372 then 0x800016ca798c5d5ccc9e622789f152a31af else 0)) else (if j < 374 then (if j = 373 then 0x800016a269979b5c58cb5ce77a2969a459b else 0) else (if j < 375 then (if j = 374 then 0x8000159aac891bce70735f68c9fd53a4da0 else 0) else (if j = 375 then 0x8000173e8e8b59fc4cc75d682a1552a59a5 else 0))))) else (if j < 440 then (if j < 401 then (if j < 400 then (if j = 398 then 0x800015e19e9ca517664e7798199e1a71a5a else 0) else (if j = 400 then 0x80001555d585aaf7d61d73d6d9a23a75e4e else 0)) else (if j < 402 then (if j = 401 then 0x80001601e077a988ae0273175972337a24b else 0) else (if j < 421 then (if j = 402 then 0x800014bdb4946837da54779699be2374a55 else 0) else (if j = 421 then 0x803dc713467ec023ffff59b833a1f65fab3 else 0)))) else (if j < 442 then (if j < 441 then (if j = 440 then 0x803ff591be5a2018635d5c9b4ad11e7cf16 else 0) else (if j = 441 then 0x8000163a96915bbe803f5d67da0555a8da3 else 0)) else (if j < 450 then (if j = 442 then 0x800015e29d9bd73e088c5568da5967a9589 else 0) else (if j < 454 then (if j = 450 then 0x800017028d8e985caccc5b27da155ca8d9c else 0) else (if j = 454 then 0x8000174e8591d66aa9555a27aa2d6ba6195 else 0))))))) else (if j < 658 then (if j < 514 then (if j < 482 then (if j < 479 then (if j < 478 then (if j = 477 then 0x800016a97392a437fe5a78d8a9661a6fa60 else 0) else (if j = 478 then 0x800015bd87936787766a7917998a246f260 else 0)) else (if j < 480 then (if j = 479 then 0x80001591889225489257771789a61774a59 else 0) else (if j < 481 then (if j = 480 then 0x800015818e8969989e30745729aa327524f else 0) else (if j = 481 then 0x800015b53da624673eaa7d5819960e68e6f else 0)))) else (if j < 484 then (if j < 483 then (if j = 482 then 0x800016090c96e7082ea17bd7d9861e69a6a else 0) else (if j = 483 then 0x800015719b7ee918925c7916c97a2a73a59 else 0)) else (if j < 485 then (if j = 484 then 0x8000162152896568da7a7ad7b96e1a70262 else 0) else (if j < 486 then (if j = 485 then 0x80001485429a287842a37ad699ce1d6de62 else 0) else (if j = 486 then 0x800015ed249f626826ba8098096e0a68271 else 0))))) else (if j < 638 then (if j < 560 then (if j < 519 then (if j = 514 then 0x803ff8fe28546e3739945fd61bcd03c122d else 0) else (if j = 519 then 0x803ffa5607496f85ddcd61559bc91cc3e08 else 0)) else (if j < 598 then (if j = 560 then 0x800016666b62e41991cc591ea909bf99a50 else 0) else (if j < 636 then (if j = 598 then 0x803ff8ea033dafe841bc6ad62ba901c060c else 0) else (if j = 636 then 0x80001582a55aefd8a16137aa2bfd1f97602 else 0)))) else (if j < 640 then (if j < 639 then (if j = 638 then 0x80001592c14bb4f8fd1531aabc391e99df7 else 0) else (if j = 639 then 0x800014e6ba42b6e95534326a8c49149c1f4 else 0)) else (if j < 641 then (if j = 640 then 0x800016727759ee29c92b39a9bbc1359a5ef else 0) else (if j < 645 then (if j = 641 then 0x8000156e755f6e6989613a29cbd52299dfb else 0) else (if j = 645 then 0x800016a68c532d98bd703ca96bb53a979f1 else 0)))))) else (if j < 704 then (if j < 695 then (if j < 691 then (if j < 690 then (if j = 658 then 0x803ff5710a606688f76d589a1aa0f29730a else 0) else (if j = 690 then 0x800015c604bed8f74e353ae6dc253485a59 else 0)) else (if j < 692 then (if j = 691 then 0x8000159249b1d807065139e74be53a83e64 else 0) else (if j < 694 then (if j = 692 then 0x80001685f1c055976e413726bc2d3c86e5b else 0) else (if j = 694 then 0x800016b5a5d058c686463727ac75288465a else 0)))) else (if j < 699 then (if j < 696 then (if j = 695 then 0x8000177963de16e6724533a7ccf11f84254 else 0) else (if j = 696 then 0x8000162defc6d8067e5436e79c692883663 else 0)) else (if j < 702 then (if j = 699 then 0x800016fd92c69856e25f3966bc213385e65 else 0) else (if j < 703 then (if j = 702 then 0x800017b567df5545b67631a81cfd1682a64 else 0) else (if j = 703 then 0x800018d0e8dfd6d6367234e74cf11c8465b else 0))))) else (if j < 746 then (if j < 706 then (if j < 705 then (if j = 704 then 0x80001900c3f1d5758e8230a88d3d1183a56 else 0) else (if j = 705 then 0x800018c500db15264e8434a73c852b86262 else 0)) else (if j < 707 then (if j = 706 then 0x80001a045cf195e572a633684cd51a84e5b else 0) else (if j < 745 then (if j = 707 then 0x800015129d6d2c086d863b2a5bc91a93e10 else 0) else (if j = 745 then 0x80001b4026f0558506b432682d3d0e83a5c else 0)))) else (if j < 749 then (if j < 747 then (if j = 746 then 0x8006ccec01d918b486b541273c992c80a45 else 0) else (if j < 748 then (if j = 747 then 0x8001cbf001e456852ec038678c952384e5e else 0) else (if j = 748 then 0x80079c9001d75894e6bc43670c213f82a42 else 0))) else (if j < 750 then (if j = 749 then 0x800a5eb801b49ad46eb54b266bd14880640 else 0) else (if j < 751 then (if j = 750 then 0x800bfffc3584de24baa85025eb655c7fe3b else 0) else (if j = 751 then 0x80001f681ea1dbd41abb37e88cbd178165e else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 209 oHint uHint (209+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 209 oHint uHint (209+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 209 oHint uHint (209+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 209 oHint uHint (209+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 209 oHint uHint (209+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 209 oHint uHint (209+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 209 oHint uHint (209+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 209 oHint uHint (209+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 209 oHint uHint (209+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 209 oHint uHint (209+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 209 oHint uHint (209+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 209 oHint uHint (209+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 209 oHint uHint (209+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 209 oHint uHint (209+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 209 oHint uHint (209+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 209 oHint uHint (209+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 209 oHint uHint (209+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 209 oHint uHint (209+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 209 oHint uHint (209+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 209 oHint uHint (209+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 209 oHint uHint (209+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 209 oHint uHint (209+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 209 oHint uHint (209+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 209 oHint uHint (209+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 209 oHint uHint (209+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 209 oHint uHint (209+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 209 oHint uHint (209+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 209 oHint uHint (209+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 209 oHint uHint (209+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 209 oHint uHint (209+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 209 oHint uHint (209+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 209 oHint uHint (209+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 209 oHint uHint (209+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 209 oHint uHint (209+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 209 oHint uHint (209+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 209 oHint uHint (209+k)) 560 14 := by
  decide +kernel


theorem checked : Rows 209 210 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272))))) (append_segment (append_segment (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416)))) (append_segment (append_segment (append_segment pass432 pass448) (append_segment pass464 pass480)) (append_segment (append_segment pass496 pass512) (append_segment pass528 (append_segment pass544 pass560))))))

end Row209

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
