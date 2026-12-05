import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row052

private def oHint (j : Nat) : Nat := (if j < 476 then (if j < 388 then (if j < 385 then (if j < 108 then (if j = 107 then 0x44aed3ab2204bff74e0603b4fafcb7d21ca else 0) else (if j < 384 then (if j = 108 then 0x45ef92976317fff665f406353a90d4d09c2 else 0) else (if j = 384 then 0xa891195ad50e2834370a49ede950019a325 else 0))) else (if j < 386 then (if j = 385 then 0xad11298ae20c67b43eff4a2fc938019232b else 0) else (if j < 387 then (if j = 386 then 0xad52d91ed70ba5a57ef851af89280192316 else 0) else (if j = 387 then 0xb0935996c114a435aed853f12900018f709 else 0)))) else (if j < 469 then (if j < 467 then (if j = 388 then 0xac9068dafe0da634d2fd476f0964018ef44 else 0) else (if j < 468 then (if j = 467 then 0xb19288fee611a7c443094eeea910018f741 else 0) else (if j = 468 then 0xb212f94ac11c26347afb512f88e8019172c else 0))) else (if j < 473 then (if j < 472 then (if j = 469 then 0xb613f966cd176544e2ef543118d4018ab26 else 0) else (if j = 472 then 0xb55198e70612644516ed4a7189200182b51 else 0)) else (if j < 474 then (if j = 473 then 0xb05358aad41665b50f0952aea900019232c else 0) else (if j = 474 then 0xb6d55946ba1de2c5fad25931a8c00189f11 else 0))))) else (if j < 610 then (if j < 518 then (if j < 507 then (if j = 476 then 0xb815b8dac21da544ef0359b008a4018b72c else 0) else (if j < 517 then (if j = 507 then 0xce621a9d53ffc662faebc615ff540234ad2 else 0) else (if j = 517 then 0x3f5957b4dbd2e618e1543e4dccecc0ffe28 else 0))) else (if j < 608 then (if j < 591 then (if j = 518 then 0x3e5876b517d6665a18f5418b9cf4ddffe20 else 0) else (if j = 591 then 0x3fd8f65d2ad2e6fbb89842cddcb8d4ffe0d else 0)) else (if j < 609 then (if j = 608 then 0x6a2dd4f8f3973ff8357657a67d86073edbe else 0) else (if j = 609 then 0x6aee0534c197bff8b97553680d4a003ddcc else 0)))) else (if j < 613 then (if j < 611 then (if j = 610 then 0x656e655907a2bff7bd3657e4fe16103e9a6 else 0) else (if j < 612 then (if j = 611 then 0x69aeb518f89abff855515626cdc6033bdbb else 0) else (if j = 612 then 0x6a6e25211194fff7d96c58e65dc5fb3ddba else 0))) else (if j < 616 then (if j < 615 then (if j = 613 then 0x62ee65bd23a6bff71d175664fe7601405a0 else 0) else (if j = 615 then 0x61efa5a10cb2fff780ed4fa69e7a063bda8 else 0)) else (if j < 617 then (if j = 616 then 0x676e8568f9a17ff7fd385067bdc1fa3e1c4 else 0) else (if j = 617 then 0x65ae05acdd9f7ff7c55952e6dda60e3f5b8 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 360 then (if j < 286 then (if j < 190 then (if j < 136 then (if j < 103 then (if j < 101 then (if j = 99 then 0x8000182ddba0a0553644719e2a65859d1c0 else 0) else (if j < 102 then (if j = 101 then 0x800017fa0493dde59a67725f1a15729f9c8 else 0) else (if j = 102 then 0x80001815b791dc566e986fde1a155ca39e9 else 0))) else (if j < 134 then (if j < 104 then (if j = 103 then 0x800018f5ce96dd65f246755e9a256e9d5d1 else 0) else (if j = 104 then 0x800018ee04a0a5a4e1af8661b9a9d875db2 else 0)) else (if j < 135 then (if j = 134 then 0x80001a611d6baac6c63f8dd0f65606c2619 else 0) else (if j = 135 then 0x800019c550646647ba5b8c5246620abae1f else 0)))) else (if j < 166 then (if j < 137 then (if j = 136 then 0x800019493852a8f8867e8c52060e27b8222 else 0) else (if j < 138 then (if j = 137 then 0x80001978f56eec877a498bd1e61a14c0e18 else 0) else (if j = 138 then 0x8000191d5c77aae6f2138a12669a05c1208 else 0))) else (if j < 186 then (if j < 172 then (if j = 166 then 0x803fbffd344266342a5935188c8da2e015a else 0) else (if j = 172 then 0x80001ea5e7156ac3668c8f16d7a9ba99e59 else 0)) else (if j < 189 then (if j = 186 then 0x800019a9c16224473a3a8416b745f59ee4b else 0) else (if j = 189 then 0x80001a292b54e89872548f11761a18bc21f else 0))))) else (if j < 246 then (if j < 193 then (if j < 191 then (if j = 190 then 0x800019a9646c273826068c12968201be211 else 0) else (if j < 192 then (if j = 191 then 0x800018fd1867ad884e1f8b52061222c020e else 0) else (if j = 192 then 0x8000197955646c970a2f8d11065a1fbf20e else 0))) else (if j < 238 then (if j < 194 then (if j = 193 then 0x8000184d6f702bb7ca108e5396362eb3e08 else 0) else (if j = 194 then 0x800019317263ac2831e58ed2064a26bae05 else 0)) else (if j < 241 then (if j = 238 then 0x803ffa170c7c60b0de3b7607e8f1f4e85d5 else 0) else (if j = 241 then 0x803ff892d064a552ee6771c869120de25d8 else 0)))) else (if j < 251 then (if j < 248 then (if j = 246 then 0x803ffe95a63c2933b24839167cb5c0dad5c else 0) else (if j < 250 then (if j = 248 then 0x803ffbf5cd69ab14cdb038565c01d1db17c else 0) else (if j = 250 then 0x803ffebd3949aae4e2103256dcc1b4da97a else 0))) else (if j < 265 then (if j < 262 then (if j = 251 then 0x803ffb2e753fab03b6234ad75bbe1bb9d72 else 0) else (if j = 262 then 0x803ffe69ad3e6d63e1f140d78c45ccce16f else 0)) else (if j < 270 then (if j = 265 then 0x803ff65f208529f2d1df72873981f7e29d7 else 0) else (if j = 270 then 0x80001cb9a65c628681f47c22d671489b690 else 0)))))) else (if j < 330 then (if j < 321 then (if j < 314 then (if j < 289 then (if j = 286 then 0x800018563f739ff666466b6157313aaee77 else 0) else (if j < 307 then (if j = 289 then 0x8000187e33711bd77e4c68e0e79118b5277 else 0) else (if j = 307 then 0x8013d50271914ceffd3b5d9e39a942c09fd else 0))) else (if j < 317 then (if j < 316 then (if j = 314 then 0x8008d77edc88dbcd90017321aa50f194639 else 0) else (if j = 316 then 0x80001912aa90a06950707b207ac0d18fa40 else 0)) else (if j < 320 then (if j = 317 then 0x80001872af949e0a885c7820ead0d68d644 else 0) else (if j = 320 then 0x80001896a5895eb8a0f77b207a8cef8ba40 else 0)))) else (if j < 324 then (if j < 322 then (if j = 321 then 0x800019da5e9060b5d16582de8a850b87e36 else 0) else (if j < 323 then (if j = 322 then 0x800019565f955df68d6e809f2a910f8523a else 0) else (if j = 323 then 0x800019828a965ca884cb7f602ab4e88863e else 0))) else (if j < 326 then (if j < 325 then (if j = 324 then 0x8000180690931b49c4f97960ba9cf888e42 else 0) else (if j = 325 then 0x8000196a88905a070578815fea7d0784a3b else 0)) else (if j < 328 then (if j = 326 then 0x80001a5e4a985c33f1fb88dd8a8d2980632 else 0) else (if j = 328 then 0x8000195a799bd698254b80a02ab50082a3d else 0))))) else (if j < 353 then (if j < 349 then (if j < 331 then (if j = 330 then 0x80001716c297146cf8947521eac0e38a248 else 0) else (if j < 348 then (if j = 331 then 0x80001a42479a987569d888de7a951d7ea35 else 0) else (if j = 348 then 0x8015d51a728d4cdffd46611e49615cb9dff else 0))) else (if j < 351 then (if j < 350 then (if j = 349 then 0x8014a4fa76894f8ffd2f5f5e09455bbda02 else 0) else (if j = 350 then 0x801174be9489917ffcfe58ddb99934c9205 else 0)) else (if j < 352 then (if j = 351 then 0x800de4be9882144ffcea535d999920d2608 else 0) else (if j = 352 then 0x8012e4a27284d45ffd0d5d9db93552c2603 else 0)))) else (if j < 356 then (if j < 354 then (if j = 353 then 0x800824069280554ffd144add59c4efe3e0b else 0) else (if j < 355 then (if j = 354 then 0x800d94768c81534ffd1d519ce96920d860c else 0) else (if j = 355 then 0x800a14466d81d3dffd3d4e5cd9710be0e0a else 0))) else (if j < 358 then (if j < 357 then (if j = 356 then 0x8001645a8e7a91effd513e5c69d8c1fba14 else 0) else (if j = 357 then 0x8003645e777990fffd7c421cb980dbf6e10 else 0)) else (if j < 359 then (if j = 358 then 0x8009c432867752dffd624c9d49490be2210 else 0) else (if j = 359 then 0x80022396757bd06fd1bb3e5bd9c8b8ffe1b else 0))))))) else (if j < 661 then (if j < 375 then (if j < 368 then (if j < 363 then (if j < 361 then (if j = 360 then 0x8033a4f22f621e6d4dcb551458b938ffdf7 else 0) else (if j < 362 then (if j = 361 then 0x8034262ddd629d7cf5f3509568b936ffdfc else 0) else (if j = 362 then 0x8033c545eb67df6d05e652d538a53bffdf6 else 0))) else (if j < 366 then (if j < 365 then (if j = 363 then 0x8033f40e3763e09d4dd156d438c13bffded else 0) else (if j = 365 then 0x8033a501f2615fad0607545468b946ffded else 0)) else (if j < 367 then (if j = 366 then 0x803485820b5f5fcd11d0525538dd2affdf9 else 0) else (if j = 367 then 0x8033a649ce59dfecf9f6501518e134ffdfb else 0)))) else (if j < 371 then (if j < 369 then (if j = 368 then 0x803484cdf76220ccf9fd5414f8d539ffdec else 0) else (if j < 370 then (if j = 369 then 0x8034560dac5ce03cca22505568d53effdf1 else 0) else (if j = 370 then 0x803446256765a05cc6404ed5f89d4dffdee else 0))) else (if j < 373 then (if j < 372 then (if j = 371 then 0x803404f9a96ba12ce21c52d5789549ffdeb else 0) else (if j = 372 then 0x80001526647654fcedee431d29a0d0f261a else 0)) else (if j < 374 then (if j = 373 then 0x800014ce507bd1ade1fb415cb990ccf8619 else 0) else (if j = 374 then 0x8000b3ba8e70d1df91bd3d5ca998b8ffe1c else 0))))) else (if j < 450 then (if j < 417 then (if j < 376 then (if j = 375 then 0x80001582736f123d39fe411d3968d9f5a1a else 0) else (if j < 415 then (if j = 376 then 0x8033c519f25be18d31ee541488d53bffdf0 else 0) else (if j = 415 then 0x8000164532a12199e62f4495ca5a3c9e23e else 0))) else (if j < 442 then (if j < 441 then (if j = 417 then 0x8000191e7098d4f67df5825f8a7d247fe3a else 0) else (if j = 441 then 0x800294566978ce0fbdcf3e5bb990caffe1a else 0)) else (if j < 449 then (if j = 442 then 0x8002742261790ebfe5cf3f9bf958d4ffe12 else 0) else (if j = 449 then 0x800016324074931b6257471d6938f3ea621 else 0)))) else (if j < 453 then (if j < 451 then (if j = 450 then 0x8001251a6a6e0e1eba083d9c294cd4ffe1d else 0) else (if j < 452 then (if j = 451 then 0x800014f6407850cd8634419c695cd2fa21e else 0) else (if j = 452 then 0x800015f24f6f933c4232441ce95ce4f0a20 else 0))) else (if j < 455 then (if j < 454 then (if j = 453 then 0x8000156e5074557b9a46475d9954e0ebe21 else 0) else (if j = 454 then 0x800015966b6d102cc648415d2928dff7a1d else 0)) else (if j < 567 then (if j = 455 then 0x800015be4b6dcf2cde65415c7910e3f9a23 else 0) else (if j = 567 then 0x8035cffdc4855395b97fdbdac729d96e57e else 0)))))) else (if j < 680 then (if j < 672 then (if j < 665 then (if j < 662 then (if j = 661 then 0x8000184de998e5b51601751fca9a028a95b else 0) else (if j < 664 then (if j = 662 then 0x80001971d8a3a04569df745f4ac1f08b567 else 0) else (if j = 664 then 0x8000191df999a37551cf741fca8dfa8c560 else 0))) else (if j < 667 then (if j < 666 then (if j = 665 then 0x8000197220a462953d796d9feacdf58f55f else 0) else (if j = 666 then 0x8000191a24a0a0057db46f203aa9ea90563 else 0)) else (if j < 669 then (if j = 667 then 0x8000193e4a9c2404d5816fe0ea7dfd8e556 else 0) else (if j = 669 then 0x80001891dda622f4721e759f6ad9fb8a155 else 0)))) else (if j < 675 then (if j < 673 then (if j = 672 then 0x803a902fff3719693b2559e7f8ac9782751 else 0) else (if j < 674 then (if j = 673 then 0x803b31bbff2b5cd8130b546708c46f8b371 else 0) else (if j = 674 then 0x803ad007b85959b89713586678b0898af54 else 0))) else (if j < 677 then (if j < 676 then (if j = 675 then 0x8039e007a8599b08a30b586748a48289f54 else 0) else (if j = 676 then 0x8038f0077b66d7a933135be5c878be85f3c else 0)) else (if j < 679 then (if j = 677 then 0x803ff03bbd4e17986b5b4ca5b8bc568efad else 0) else (if j = 679 then 0x803fa007bb4899488f5c4b26c8bc418e3b7 else 0))))) else (if j < 710 then (if j < 683 then (if j < 681 then (if j = 680 then 0x803ff332dd5f1807238b462378b453973c9 else 0) else (if j < 682 then (if j = 681 then 0x803ff07f2778d9074b694924e8ac36993bb else 0) else (if j = 682 then 0x803920070d8659788b1158e53878a18db49 else 0))) else (if j < 686 then (if j < 685 then (if j = 683 then 0x803d7007008f5677fb4f512428907a93b81 else 0) else (if j = 685 then 0x803ff04ec68a56e8137f49a4689055947ba else 0)) else (if j < 687 then (if j = 686 then 0x803ff0622bb858b6d79047e3a8902fa13b7 else 0) else (if j = 687 then 0x803c10067bac57b80f475363c8688a9536c else 0)))) else (if j < 716 then (if j < 713 then (if j = 710 then 0x803ffa45dc645ec47ef9bcd7492cf8971f9 else 0) else (if j < 715 then (if j = 713 then 0x803ff67d888f998497dc3fe158b438a67dc else 0) else (if j = 715 then 0x803ff3b99fb315862bbd45215880639ebc4 else 0))) else (if j < 759 then (if j < 718 then (if j = 716 then 0x803ff3c9ca9b96e6d7ad41a2c8a8439e3d3 else 0) else (if j = 718 then 0x803f387880a89984abff3f6028ac4da6fd9 else 0)) else (if j < 761 then (if j = 759 then 0x803ff82dd2831fa0b3ee402408c2a65e277 else 0) else (if j = 761 then 0x803ff61e4da8661216a54722d7f6ff52673 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 52 oHint uHint (52+k)) 720 11 := by
  decide +kernel


theorem checked : Rows 52 53 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352))))) (append_segment (append_segment (append_segment (append_segment pass368 pass384) (append_segment pass400 (append_segment pass416 pass432))) (append_segment (append_segment pass448 (append_segment pass464 pass480)) (append_segment pass496 (append_segment pass512 pass528)))) (append_segment (append_segment (append_segment pass544 (append_segment pass560 pass576)) (append_segment pass592 (append_segment pass608 pass624))) (append_segment (append_segment pass640 (append_segment pass656 pass672)) (append_segment pass688 (append_segment pass704 pass720))))))

end Row052

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
