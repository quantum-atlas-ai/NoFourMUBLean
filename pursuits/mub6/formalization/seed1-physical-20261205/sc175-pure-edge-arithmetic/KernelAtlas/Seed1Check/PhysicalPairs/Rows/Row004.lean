import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row004

private def oHint (j : Nat) : Nat := (if j < 290 then (if j < 269 then (if j < 266 then (if j < 202 then (if j = 195 then 0xba54105af572a335bf817feeaa864f00638 else 0) else (if j < 203 then (if j = 202 then 0xadd32006b68723a65f558cea2b6a68055e4 else 0) else (if j = 203 then 0xa5d61006a990a2f737128e280ada51195e8 else 0))) else (if j < 267 then (if j = 266 then 0xc194719ef3646344dba474b20a0a520064b else 0) else (if j < 268 then (if j = 267 then 0xc6149286ef6062b47b9f6fb1b9b65c00671 else 0) else (if j = 268 then 0xbd541172d67423050b8581ae8a467000622 else 0)))) else (if j < 286 then (if j < 270 then (if j = 269 then 0xb993d1aec969a3858b857c6dbaca6e00626 else 0) else (if j < 271 then (if j = 270 then 0xce56b61e8973610492ee7032988e830067c else 0) else (if j = 271 then 0xc0959182e969a2757f84796eda16610065a else 0))) else (if j < 288 then (if j < 287 then (if j = 286 then 0xb194d006be8da2a62f518faadab270099e1 else 0) else (if j = 287 then 0xb69400deb67ce305f76c87aafb027e00605 else 0)) else (if j < 289 then (if j = 288 then 0xb4559006d48262863f6587acca7e5d08608 else 0) else (if j = 289 then 0xa85390068d92a326b34491a82bb67a0a9b5 else 0))))) else (if j < 456 then (if j < 445 then (if j < 443 then (if j = 290 then 0xba5451d2ad7423255f80836c6abe8d00603 else 0) else (if j < 444 then (if j = 443 then 0xa332b688d5e7e29c38c79890787bff634fd else 0) else (if j = 444 then 0xa133f6d8caf41f7cfc8ca80e5823ff664ec else 0))) else (if j < 447 then (if j < 446 then (if j = 445 then 0xa3f2f72cc1ed5ebc44d69c50781bff670f9 else 0) else (if j = 446 then 0xa3f2174c86f09fac88db97513837ff65cfe else 0)) else (if j < 448 then (if j = 447 then 0x9f334654e8f4e10c14ae970ec867ff6910c else 0) else (if j = 448 then 0x9eb3c6ccaafd1eace49e9d8ea893ff674f0 else 0)))) else (if j < 504 then (if j < 457 then (if j = 456 then 0xa0332730b8fb5cac20cf958f882fff6c109 else 0) else (if j < 503 then (if j = 457 then 0x9f7476b0d0f21edcb8b5a00ee8d7ff658da else 0) else (if j = 503 then 0xa670a6dc96e722dbcd098813087bff63915 else 0))) else (if j < 506 then (if j < 505 then (if j = 504 then 0xa2b176bca9f3211bacf387d18873ff6811e else 0) else (if j = 505 then 0xa1f2a67cb0ece22c5cd89090f90bff628f3 else 0)) else (if j < 507 then (if j = 506 then 0xa1f31664d8e7622c04e38fd1091bff630f0 else 0) else (if j = 507 then 0xa271b4218ad7e4e991687e90a8c3ff69533 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 438 then (if j < 300 then (if j < 83 then (if j < 16 then (if j < 13 then (if j < 11 then (if j = 10 then 0x8000169e716823181e0b93dff7ba2064617 else 0) else (if j < 12 then (if j = 11 then 0x800016d65265e3c915dc90a097ae2467211 else 0) else (if j = 12 then 0x800016ddf775a1c926128f5ee79a3269e1b else 0))) else (if j < 14 then (if j = 13 then 0x800015cdfa8722986a2e911cf7fa3e69211 else 0) else (if j < 15 then (if j = 14 then 0x80001756a868216801c79aa177721b60e0a else 0) else (if j = 15 then 0x800016a24181e17849e3979e87ba3865603 else 0)))) else (if j < 20 then (if j < 18 then (if j = 16 then 0x800017d241729e484a0798a0472e266421d else 0) else (if j < 19 then (if j = 18 then 0x800014d9497beb89e266841898ca746ce11 else 0) else (if j = 19 then 0x8000147dbb81ab99e1f17a18e8f274789fb else 0))) else (if j < 23 then (if j = 20 then 0x800014a1cc76ebb93e287e58a8c27773a0a else 0) else (if j < 25 then (if j = 23 then 0x8000149df29168b8a1ee7698791a7579a01 else 0) else (if j = 25 then 0x800015b1fd80e6d925dc7659a8da697b205 else 0))))) else (if j < 108 then (if j < 86 then (if j < 84 then (if j = 83 then 0x8000164e935b668845ef8f6127f61d63611 else 0) else (if j < 85 then (if j = 84 then 0x8000164a2c60a81909f786dff7f63368e19 else 0) else (if j = 85 then 0x8000171a63636648e5a88de187b22d6520a else 0))) else (if j < 88 then (if j = 86 then 0x8000180a5a5fa13881ee9461c72e2063620 else 0) else (if j < 104 then (if j = 88 then 0x8000163a2f8324d7edeb8adda74a4a70a21 else 0) else (if j = 104 then 0x803917fdd7f4d66469e85f63affd1767d8c else 0)))) else (if j < 172 then (if j < 110 then (if j = 108 then 0x800014edfd83ab4915c1751938e68079dfb else 0) else (if j < 111 then (if j = 110 then 0x8000164d98836788be217a99688e767361d else 0) else (if j = 111 then 0x800015fe1288a6d821d67419c8de7279608 else 0))) else (if j < 264 then (if j < 262 then (if j = 172 then 0x80060c4e67006c34d6835f67e4ca4179a9e else 0) else (if j = 262 then 0x803fffd0828be8868d32df0acc7e368487a else 0)) else (if j < 299 then (if j = 264 then 0x80373ffd495e23a3ba14c9518ada2f820d7 else 0) else (if j = 299 then 0x800017d2388b0aac060585e769895d8d178 else 0)))))) else (if j < 424 then (if j < 372 then (if j < 333 then (if j < 302 then (if j = 300 then 0x800016d2179882ddfa3286e70971678e96c else 0) else (if j < 305 then (if j = 302 then 0x800017ca35854b7c061386e6b95d6390577 else 0) else (if j = 305 then 0x80001696228f8c5c662386a74959708b575 else 0))) else (if j < 335 then (if j = 333 then 0x80001742058f894d720488673951558dd82 else 0) else (if j < 336 then (if j = 335 then 0x8000a7ae3e88001e961a892769254d91d7f else 0) else (if j = 336 then 0x8005b6a21896801e8e4b8666b909768a98f else 0)))) else (if j < 375 then (if j < 373 then (if j = 372 then 0x803b04da0f945ddffc8bb319f88e933e1f3 else 0) else (if j < 374 then (if j = 373 then 0x803ed4a1eda49bbffc9fb75868a2c23b9d2 else 0) else (if j = 374 then 0x8037141e48891ceffcbdaa19c8ba834a9ee else 0))) else (if j < 420 then (if j < 415 then (if j = 375 then 0x803f553e3e93995ffc90b397e8b6c53a5e6 else 0) else (if j = 415 then 0x803ff465bda15a692ebede5ef89df87ac97 else 0)) else (if j < 421 then (if j = 420 then 0x80001a8632959c1465f1a1e6b6d2c46091d else 0) else (if j = 421 then 0x8000193e748c8fa84df5a22686b6bf5e530 else 0))))) else (if j < 431 then (if j < 428 then (if j < 426 then (if j = 424 then 0x8000189ee580ad54e0edab69892e9834511 else 0) else (if j < 427 then (if j = 426 then 0x800018faab90292564f3a7e9b9168c3492a else 0) else (if j = 427 then 0x8000199ea49d69e450d3ab29a8fea32f91f else 0))) else (if j < 429 then (if j = 428 then 0x800018eab59d68a3c524a8e9f8be9836122 else 0) else (if j < 430 then (if j = 429 then 0x800018de937fab4630ffa668f9528836d2a else 0) else (if j = 430 then 0x8000199e828cebb554dca9a8f9469f3151d else 0)))) else (if j < 434 then (if j < 432 then (if j = 431 then 0x8000187e679e2944e53aa32968e69538532 else 0) else (if j < 433 then (if j = 432 then 0x8000196a5791a7c65100a3a9093e8435d3e else 0) else (if j = 433 then 0x800018f25987e775e95ea228990a803e13c else 0))) else (if j < 436 then (if j < 435 then (if j = 434 then 0x800019ee4193a7854931a668791a9237131 else 0) else (if j = 435 then 0x800019620691a806594ba0682936863b144 else 0)) else (if j < 437 then (if j = 436 then 0x800018ca5db0e573f959a2a9d8969538d3c else 0) else (if j = 437 then 0x8000187a4ea8e465894b9f29e8ca803a14e else 0))))))) else (if j < 588 then (if j < 518 then (if j < 452 then (if j < 449 then (if j < 439 then (if j = 438 then 0x8000193604b0647515639ee8f8c68e3a14f else 0) else (if j < 442 then (if j = 439 then 0x800018a21da2a545458d9da8b8b6854054d else 0) else (if j = 442 then 0x803b645e2ba0d7cffcc1acd848c6bf469c9 else 0))) else (if j < 450 then (if j = 449 then 0x803ff605dea798bc2172b19838d6db409af else 0) else (if j < 451 then (if j = 450 then 0x803ff4c2419d982ff898ad98392ae238dc5 else 0) else (if j = 451 then 0x803ff4b1dfa9d9be292cb3d7d8feda3ddaf else 0)))) else (if j < 455 then (if j < 453 then (if j = 452 then 0x803ff57df79e1d0eb8b2b15998eec735dd7 else 0) else (if j < 454 then (if j = 453 then 0x803ff4b5e59a9d2dcd40b857c8f6b33c5cd else 0) else (if j = 454 then 0x803ff5723a9ad4bd655baf1688fedf421bf else 0))) else (if j < 511 then (if j = 455 then 0x803ff57e13a9143c2d9faa97794ef443194 else 0) else (if j < 512 then (if j = 511 then 0x8039b5b3c166204928ed5d3ff6b5794ee2e else 0) else (if j = 512 then 0x803a94cbdc64e0ab74785afff701754c632 else 0))))) else (if j < 541 then (if j < 538 then (if j < 536 then (if j = 518 then 0x80398617c465a4b844c556fff7117350631 else 0) else (if j < 537 then (if j = 536 then 0x803ff07697aedaf9528ccd5617edf34965d else 0) else (if j = 537 then 0x80001ac683908de9c53c8d69aa790894d34 else 0))) else (if j < 539 then (if j = 538 then 0x800019863d8b15e9697e90285a112b90d45 else 0) else (if j < 540 then (if j = 539 then 0x800019561ba51649214f9527aa5d1992137 else 0) else (if j = 540 then 0x8000194a88a292c8fd3092689aad0c9212c else 0)))) else (if j < 557 then (if j < 542 then (if j = 541 then 0x800018c1ef9a9879a18894e70a0d3291d3d else 0) else (if j < 556 then (if j = 542 then 0x8000181a3ea21a49054d96e74a35268f93a else 0) else (if j = 556 then 0x8000186e408bda2a0d5194a7ea012990540 else 0))) else (if j < 584 then (if j < 559 then (if j = 557 then 0x80001846939792e9d15b91a85a891f93124 else 0) else (if j = 559 then 0x800016ea6c9f590a054c97276a592691d25 else 0)) else (if j < 587 then (if j = 584 then 0x803a242fcc7c113da8bb667ff5f1844ae3a else 0) else (if j = 587 then 0x803634278d8789bffcaf6afa465da250234 else 0)))))) else (if j < 688 then (if j < 641 then (if j < 636 then (if j < 618 then (if j = 588 then 0x803a8407fe6b995e003c5d3ff6e57b4823a else 0) else (if j < 634 then (if j = 618 then 0x8000191e25691a8786668fed14e9e95367e else 0) else (if j = 634 then 0x8000199aa7505886aa795fe2dc514577e10 else 0))) else (if j < 638 then (if j = 636 then 0x8034663a1f4abff7d9378dd705177972dcc else 0) else (if j < 639 then (if j = 638 then 0x803336622348fff7f12a8957259b64711d6 else 0) else (if j = 639 then 0x8033560a1f437ff845438b57858f5971dd1 else 0)))) else (if j < 674 then (if j < 671 then (if j = 641 then 0x8035c611ec4dfff8e1269056d4f78d711c1 else 0) else (if j < 673 then (if j = 671 then 0x803ff88d8990f556e5023faa4ace0743e8b else 0) else (if j = 673 then 0x80001d02a323a1b51a31cea325120d4ea07 else 0))) else (if j < 680 then (if j < 677 then (if j = 674 then 0x80001ad2b63cdf15b643c423e53e0352616 else 0) else (if j = 677 then 0x80001c6aa7285ef5525acde39502044da16 else 0)) else (if j < 684 then (if j = 680 then 0x80001e627414a0f4c666d2e304ce124ae15 else 0) else (if j = 684 then 0x80029ffe2a076464ae50cea20506224ea08 else 0))))) else (if j < 700 then (if j < 697 then (if j < 691 then (if j = 688 then 0x80001b0e5c579ae5f65560a36c714475a06 else 0) else (if j < 696 then (if j = 691 then 0x8000186aae5e95971e9759a1fc51437d223 else 0) else (if j = 696 then 0x8000193670655766be865aa25c51437be20 else 0))) else (if j < 698 then (if j = 697 then 0x80001976795695977a9458a17c55497ea23 else 0) else (if j < 699 then (if j = 698 then 0x80001c361d4ad9763e826022ccb53e75609 else 0) else (if j = 699 then 0x80001a660d625816f2915c223c55467a61f else 0)))) else (if j < 706 then (if j < 702 then (if j = 700 then 0x80001c2de05c59b6327c5ea2fc954b76605 else 0) else (if j < 705 then (if j = 702 then 0x80001a262e6d15e6769957e28c81407be21 else 0) else (if j = 705 then 0x80001c2dad6416467eb35aa27c994579a17 else 0))) else (if j < 714 then (if j < 713 then (if j = 706 then 0x8000effd065cdb7466b76463bc954870dfd else 0) else (if j = 713 then 0x80001f963d17e3f39a61d262a49a264be12 else 0)) else (if j < 747 then (if j = 714 then 0x800a3ffdfc0fe604ce3cbfa1459224599fe else 0) else (if j = 747 then 0x80055ffcbc601ab546c86922dbbd6873a06 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 736 16 := by
  decide +kernel


private theorem pass752 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 752 16 := by
  decide +kernel


private theorem pass768 :
    segment (fun k => checkPair 4 oHint uHint (4+k)) 768 11 := by
  decide +kernel


theorem checked : Rows 4 5 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368))))) (append_segment (append_segment (append_segment (append_segment pass384 (append_segment pass400 pass416)) (append_segment pass432 (append_segment pass448 pass464))) (append_segment (append_segment pass480 (append_segment pass496 pass512)) (append_segment pass528 (append_segment pass544 pass560)))) (append_segment (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))) (append_segment (append_segment pass672 (append_segment pass688 pass704)) (append_segment (append_segment pass720 pass736) (append_segment pass752 pass768))))))

end Row004

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
