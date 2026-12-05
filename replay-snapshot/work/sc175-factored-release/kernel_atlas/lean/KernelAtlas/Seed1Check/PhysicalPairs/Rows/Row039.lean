import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row039

private def oHint (j : Nat) : Nat := (if j < 583 then (if j < 465 then (if j < 459 then (if j < 85 then (if j < 84 then (if j = 83 then 0xb86d421bff03ba98c5782771cc14afdb113 else 0) else (if j = 84 then 0xb42ea27ba6007b19b58224b13bfcacdf121 else 0)) else (if j < 440 then (if j = 85 then 0xb87031c3ff047d48f94f1833ac288dea112 else 0) else (if j < 458 then (if j = 440 then 0xc15e32131da91bf45eea647d78c192006cd else 0) else (if j = 458 then 0xbca12b657b0fa78c89e5a8eb882401a1a13 else 0)))) else (if j < 462 then (if j < 460 then (if j = 459 then 0xbe1fdb599416264c79cdaaeac84c01a59fc else 0) else (if j < 461 then (if j = 460 then 0xbaa1aab1a310a7bb8224a06b686c01a6213 else 0) else (if j = 461 then 0xbbe2ab89811a66cb95f4a2ec681401a2a1d else 0))) else (if j < 463 then (if j = 462 then 0xbc60aa958e0ba85ca601aba9f88c01a4dfa else 0) else (if j < 464 then (if j = 463 then 0xbde13b198819a6dc31e5aaaa787401a61f6 else 0) else (if j = 464 then 0xba613ab5940a287bfa21a3eb186001a5213 else 0))))) else (if j < 576 then (if j < 509 then (if j < 508 then (if j = 465 then 0xba226a7d840e695bc62ea42aa88001a560e else 0) else (if j = 508 then 0xbca0cb45930fa76c2defa66b385401a3a0d else 0)) else (if j < 510 then (if j = 509 then 0xb9e18ac9860429cbfa2ea26b086801a421b else 0) else (if j < 575 then (if j = 510 then 0xbbe1f9d1a02d628b963aa36c180401a2224 else 0) else (if j = 575 then 0x2f93875079f69b5776492dc9bb0554ffeac else 0)))) else (if j < 579 then (if j < 577 then (if j = 576 then 0x3412f688bbf31de851e63808fafd69ffe79 else 0) else (if j < 578 then (if j = 577 then 0x4012e7808fe6dd784e0d36cd1ad542ffe6d else 0) else (if j = 578 then 0x3dd1d7c890eddc270a4630cb7b7537ffe84 else 0))) else (if j < 581 then (if j = 579 then 0x4211b6f0d4ecded7f9d53b8a9b6143ffe5c else 0) else (if j < 582 then (if j = 581 then 0x3e11b700b8e89ee869e036cb4b2d5affe5b else 0) else (if j = 582 then 0x44d1681874e2db07ce5b2f4e1b5531ffe6d else 0)))))) else (if j < 629 then (if j < 623 then (if j < 620 then (if j < 619 then (if j = 583 then 0x4990b760cbe4ddc82de7394c8b8936ffe49 else 0) else (if j = 619 then 0xb62fc006549ca7f732c7513c38fdb4006ff else 0)) else (if j < 621 then (if j = 620 then 0xb8eea00626a4eab742a1543a1995cb01ed3 else 0) else (if j < 622 then (if j = 621 then 0xb8b0f09a2ba8e946b6a04d7d08e5c3006f8 else 0) else (if j = 622 then 0xb22f604e299929477ecb57f9c895e5006f5 else 0)))) else (if j < 626 then (if j < 624 then (if j = 623 then 0xaeb070066792a5979eec57ba2861b804b1a else 0) else (if j < 625 then (if j = 624 then 0xb2ae104a13972a17e2c457b87945f1006d5 else 0) else (if j = 625 then 0xae6e80061693292852d55c36d8f1ee022ee else 0))) else (if j < 627 then (if j = 626 then 0xb471008e02a5a8b776b352ba38f9de006f2 else 0) else (if j < 628 then (if j = 627 then 0xb3af60e9eea16a676aae54b9490e02006d0 else 0) else (if j = 628 then 0xaab1e0ba3293a527c2ee55f9f801da0072c else 0))))) else (if j < 649 then (if j < 632 then (if j < 630 then (if j = 629 then 0xae2e6099f89529c80ecf5b7718da10006da else 0) else (if j < 631 then (if j = 630 then 0xb6b26242ad892303ef5549fc596d970071b else 0) else (if j = 631 then 0xb0b42382cc6c2355270c493e784d9c0073f else 0))) else (if j < 646 then (if j = 632 then 0xb4eed04a5e96e3c6fb1a583739c9e7006cf else 0) else (if j < 647 then (if j = 646 then 0x3410f7604cefdcb7e25a2c4b3b094dffe9e else 0) else (if j = 647 then 0x415236b0c1e71fa921b73f8bfac151ffe4f else 0)))) else (if j < 652 then (if j < 650 then (if j = 649 then 0x4b90b674f6e12149b16d430c4b3547ffe26 else 0) else (if j < 651 then (if j = 650 then 0x4410579071e49db86e2433cdab2137ffe67 else 0) else (if j = 651 then 0x410f27c86eec9ac746742c8bebcd2cffe83 else 0))) else (if j < 654 then (if j = 652 then 0x4c0fe84077e7dcf6f255354dabb909ffe6a else 0) else (if j < 657 then (if j = 654 then 0x438eb6f4b5eade5839f334cadbc143ffe5b else 0) else (if j = 657 then 0x53ce8748b4e19869edf536cecbd522ffe30 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 449 then (if j < 254 then (if j < 124 then (if j < 109 then (if j < 75 then (if j < 70 then (if j = 67 then 0x800019868a61da17d1fa51e9f8cd558e258 else 0) else (if j < 72 then (if j = 70 then 0x800014d27ca8cf898a50442a29254f8a68c else 0) else (if j = 72 then 0x80001a728b455d976a125828f89d4c91e56 else 0))) else (if j < 76 then (if j = 75 then 0x8000191ea9619a569a3f566918c1479125a else 0) else (if j < 78 then (if j = 76 then 0x800016867f7ad8181e6b516808cd4890a7c else 0) else (if j = 78 then 0x80001436d58112799a8c4b278901169f287 else 0)))) else (if j < 115 then (if j < 113 then (if j = 109 then 0x80382a2509ffd386599c62d9fef939a1d5a else 0) else (if j < 114 then (if j = 113 then 0x80001735aa93dda722917ae588f9d372dd9 else 0) else (if j = 114 then 0x8000179ddb9e6465ba0d7fe59975f569daa else 0))) else (if j < 118 then (if j < 117 then (if j = 115 then 0x80001919c7b39de551f386a6193214581bf else 0) else (if j = 117 then 0x800017d5d1a69a56765a7fa648f1f5635d9 else 0)) else (if j < 122 then (if j = 118 then 0x80001821d599dc364e6281a638c5ec695cf else 0) else (if j = 122 then 0x800017fd978560f776647d655915c3761cf else 0))))) else (if j < 231 then (if j < 151 then (if j < 126 then (if j = 124 then 0x800017c9e39a5f76d6117f263949e4685c5 else 0) else (if j < 127 then (if j = 126 then 0x800018c5c696641605eb84a59959ea689af else 0) else (if j = 127 then 0x800017ea0896a156060b82265921ef69db2 else 0))) else (if j < 165 then (if j = 151 then 0x80001a0d246927b7825b96daa56a5a80e41 else 0) else (if j < 200 then (if j = 165 then 0x80001c94e763df376691949cb6423668e77 else 0) else (if j = 200 then 0x800018f54a6d6c975223945a95767284225 else 0)))) else (if j < 242 then (if j < 232 then (if j = 231 then 0x80378595fa31fb88e1e876de8493ff30e52 else 0) else (if j < 240 then (if j = 232 then 0x8037d5f9f43e7a785dd7731f6467ff30661 else 0) else (if j = 240 then 0x803825516f3f3a59ca28791ff443ff2c65d else 0))) else (if j < 247 then (if j < 244 then (if j = 242 then 0x80001da8c169e0d5fe9a8fdc8686306a27c else 0) else (if j = 244 then 0x80001ad14e6c23e68a66909b76c24e65e72 else 0)) else (if j < 252 then (if j = 247 then 0x80001ab97761e6664655925ad6f65a62a6c else 0) else (if j = 252 then 0x80001c50cd6aa3675a6093dc866e4367a6d else 0)))))) else (if j < 357 then (if j < 319 then (if j < 313 then (if j < 259 then (if j = 254 then 0x80001de88a59a346cea591dc66664363e85 else 0) else (if j < 292 then (if j = 259 then 0x80001d34fe6164054e95939a56ce356aa79 else 0) else (if j = 292 then 0x8000196a08679db852147d6595e1bb772a2 else 0))) else (if j < 314 then (if j = 313 then 0x800013bec8808e8f917e4862f8dd2ecd614 else 0) else (if j < 318 then (if j = 314 then 0x800014c2b4798ebde5d44a6368a13ec8e17 else 0) else (if j = 318 then 0x8003d342a184caeffdd14ca228b13acda11 else 0)))) else (if j < 325 then (if j < 320 then (if j = 319 then 0x8003140ac476476ffdef486288793ed1616 else 0) else (if j < 324 then (if j = 320 then 0x8000151e8b7391eb9a5d4ea3584d4bc4223 else 0) else (if j = 324 then 0x8000138e80820c9e12494b22887d36cf61d else 0))) else (if j < 328 then (if j < 327 then (if j = 325 then 0x8000158a8e720d2bf27c4c63382d53c6e24 else 0) else (if j = 327 then 0x800014ee4a84d07bb27451e2a86554c0624 else 0)) else (if j < 330 then (if j = 328 then 0x800015067c80498d7a4c4b62a8694dcaa1c else 0) else (if j = 330 then 0x8007a38e8c83497ffdee5161186d53cc60d else 0))))) else (if j < 385 then (if j < 373 then (if j < 359 then (if j = 357 then 0x80001882a89d5c69c48787a729bd4652267 else 0) else (if j < 372 then (if j = 359 then 0x80001762a49420ab245c82a6a991435b66b else 0) else (if j = 372 then 0x800018ca8a97a16880ab88e5c9b53f5ba5d else 0))) else (if j < 374 then (if j = 373 then 0x80001962619e9c36f14e8d6519dd5554658 else 0) else (if j < 375 then (if j = 374 then 0x800017beb1905fd9ccab8526b98d4659666 else 0) else (if j = 375 then 0x8000197e8798dd16dd2c8e25b9b14d55e56 else 0)))) else (if j < 418 then (if j < 416 then (if j = 385 then 0x80001afa955f1e4641aba6294681d267dbc else 0) else (if j < 417 then (if j = 416 then 0x8000152e6b76d08b2e9c5062f81557c222e else 0) else (if j = 417 then 0x80001466897a8a3d42814ae2f82949cce24 else 0))) else (if j < 441 then (if j < 419 then (if j = 418 then 0x800013c6ad72c65f625c466118292ee161c else 0) else (if j = 419 then 0x800013e66a81895e626a49e1984d3ed4e20 else 0)) else (if j < 442 then (if j = 441 then 0x800018867b97dce97cd68866299d5156663 else 0) else (if j = 442 then 0x800018ea77a09597dd7d8b6629cd604ee5e else 0))))))) else (if j < 598 then (if j < 564 then (if j < 455 then (if j < 452 then (if j < 450 then (if j = 449 then 0x80001a9a4c9f17134e4d9862c9f56f51245 else 0) else (if j < 451 then (if j = 450 then 0x8000196e6c9898471d8a8f2569a16052658 else 0) else (if j = 451 then 0x800019be469f16f5720491e3d9e56c51e50 else 0))) else (if j < 453 then (if j = 452 then 0x800019e64f971e161574912449b5575824f else 0) else (if j < 454 then (if j = 453 then 0x800019ca58989da4c9c69063a9cd6158a4c else 0) else (if j = 454 then 0x80001a1a749d54f46a27942479c16c5024d else 0)))) else (if j < 516 then (if j < 513 then (if j = 455 then 0x80001a42579f50740a939862c9d1814e648 else 0) else (if j < 515 then (if j = 513 then 0x800016b66854722645e57da734e7252d680 else 0) else (if j = 515 then 0x800017065a55f2b5c9ed7ca6f4e32a2f27d else 0))) else (if j < 562 then (if j < 519 then (if j = 516 then 0x8000150696487b38553c77e6f45b6925e91 else 0) else (if j = 519 then 0x800017de425b6c74ee557fa6a54af935e76 else 0)) else (if j < 563 then (if j = 562 then 0x803ff8bb3979ca873e369194d633483ea9f else 0) else (if j = 563 then 0x803ff89ad171cd17b2819bd6d587482f6c1 else 0))))) else (if j < 570 then (if j < 567 then (if j < 565 then (if j = 564 then 0x803ff7af3d5d1057b66f9a14a607273fea8 else 0) else (if j < 566 then (if j = 565 then 0x803ff8ef3f6e0d66fe349cd555db35326c4 else 0) else (if j = 566 then 0x803ff7f7465c4be80a88a4556583362e6ca else 0))) else (if j < 568 then (if j = 567 then 0x803ff9cfa17ac3a745f0969426374d386a5 else 0) else (if j < 569 then (if j = 568 then 0x803ff95b856ec846e627a214d5af3c2bed1 else 0) else (if j = 569 then 0x803ff953507644d78a4e9c9575a3542eebe else 0)))) else (if j < 573 then (if j < 571 then (if j = 570 then 0x803ff7cef7795346067997d5e5b3233aacc else 0) else (if j < 572 then (if j = 571 then 0x803ff8eefd814b06ae629dd6a5574928adf else 0) else (if j = 572 then 0x803ff7fb02828c96b27d93d5a5b3453bab7 else 0))) else (if j < 593 then (if j < 574 then (if j = 573 then 0x803ff95f398c0b25d61594d5b5db4432eca else 0) else (if j = 574 then 0x803ff85b85778c564a299953261729422b1 else 0)) else (if j < 596 then (if j = 593 then 0x800203e2ab72315dec0176e554933439284 else 0) else (if j = 596 then 0x800016ba5663349601a57ca684d7263267d else 0)))))) else (if j < 700 then (if j < 641 then (if j < 638 then (if j < 636 then (if j = 598 then 0x8000170a425230657a4d7d26a4ff202ee87 else 0) else (if j < 637 then (if j = 636 then 0x8000185e589be754e979712629b24d7155e else 0) else (if j = 637 then 0x800018ea3da62435057571a5c9ee486f55d else 0))) else (if j < 639 then (if j = 638 then 0x800018769b90693595166967296e4577570 else 0) else (if j < 640 then (if j = 639 then 0x800017ea6d8be9e5d95a6e26696e4674574 else 0) else (if j = 640 then 0x800018d64c97e46641526f26399e3d71977 else 0)))) else (if j < 644 then (if j < 642 then (if j = 641 then 0x80001812169ba5b5cdad73a589c6466d16d else 0) else (if j < 643 then (if j = 642 then 0x800018aa0e9fa39539c877a579ba486cd60 else 0) else (if j = 643 then 0x800018c1eea52215b1c876a519f2426a16a else 0))) else (if j < 670 then (if j < 645 then (if j = 644 then 0x80001931eaa9e00519e47a6509e2406ad5e else 0) else (if j = 645 then 0x800018fa5d976585256c726609864674161 else 0)) else (if j < 671 then (if j = 670 then 0x803ffce20c6f6463d5c2ce1d27f54a721ea else 0) else (if j = 671 then 0x803ffb4e1c4f30847dacc11d88a1057f9fc else 0))))) else (if j < 707 then (if j < 704 then (if j < 701 then (if j = 700 then 0x803ff2f7534f581803364f2c87ecf7493e8 else 0) else (if j < 703 then (if j = 701 then 0x803ff3a2e34f9ee66774512b57e0df51fe9 else 0) else (if j = 703 then 0x803ff11664a01618635f53aa37910d523d3 else 0))) else (if j < 705 then (if j = 704 then 0x803ff38a409616370f634d6a67b0f755fe7 else 0) else (if j < 706 then (if j = 705 then 0x803ff47246741607a38a4fa9e7bd0f4f3e5 else 0) else (if j = 706 then 0x803fd9b4e57ed9a4f3e047a8d7c4ec5b3ff else 0)))) else (if j < 745 then (if j < 708 then (if j = 707 then 0x8000180e45a5e5c499a471a5f9f64970154 else 0) else (if j < 709 then (if j = 708 then 0x800018ca02ad5f0551dc76a4ea1a356e55f else 0) else (if j = 709 then 0x800017cdfba5a36555f475e549f6436b962 else 0))) else (if j < 747 then (if j < 746 then (if j = 745 then 0x803ff684d8b295e657cc4be7a78d015dfed else 0) else (if j = 746 then 0x803f386401c996b54bfe49a5877cf06efe5 else 0)) else (if j < 749 then (if j = 747 then 0x80384bf80196da254fb0546487bd336af88 else 0) else (if j = 749 then 0x8035cbd0019d9b05179b572297b9337a761 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 39 oHint uHint (39+k)) 736 8 := by
  decide +kernel


theorem checked : Rows 39 40 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352))))) (append_segment (append_segment (append_segment (append_segment pass368 (append_segment pass384 pass400)) (append_segment pass416 (append_segment pass432 pass448))) (append_segment (append_segment pass464 (append_segment pass480 pass496)) (append_segment pass512 (append_segment pass528 pass544)))) (append_segment (append_segment (append_segment pass560 (append_segment pass576 pass592)) (append_segment pass608 (append_segment pass624 pass640))) (append_segment (append_segment pass656 (append_segment pass672 pass688)) (append_segment pass704 (append_segment pass720 pass736))))))

end Row039

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
