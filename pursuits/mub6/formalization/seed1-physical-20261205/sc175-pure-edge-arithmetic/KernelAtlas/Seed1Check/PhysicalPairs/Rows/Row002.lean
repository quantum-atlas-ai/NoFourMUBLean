import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row002

private def oHint (j : Nat) : Nat := (if j < 287 then (if j < 195 then (if j < 118 then (if j < 116 then (if j < 115 then (if j = 112 then 0xcee11ae585ef8012e746ad57e04f0f49f9c else 0) else (if j = 115 then 0xc71faab9aae94013bb12a219f1c2e949770 else 0)) else (if j < 117 then (if j = 116 then 0xcae0ab25abef40130f09a159a106f94cf8a else 0) else (if j = 117 then 0xbf217a2db2d94014d326a3d7f222eb5274c else 0))) else (if j < 120 then (if j < 119 then (if j = 118 then 0xc2a24a65b3e100146313a418317eef5276b else 0) else (if j = 119 then 0xc4248bb596d54014d2f1ac95c0bf2059754 else 0)) else (if j < 123 then (if j = 120 then 0xc9637bf5addd001472c5aa1850bf114ff68 else 0) else (if j < 125 then (if j = 123 then 0xc62059fdbee8c013ef20a559e1aedb46b82 else 0) else (if j = 125 then 0xc5e2eac5d1e0001482dba5d9a14ae74c379 else 0))))) else (if j < 267 then (if j < 203 then (if j < 202 then (if j = 195 then 0xbf914006dc706594dbca6d6a8b2ea70ca13 else 0) else (if j = 202 then 0xae51100693866635af7c7ba46bf6b8189c5 else 0)) else (if j < 266 then (if j = 203 then 0xa714e0069190e426cb2f80a40b128b29dd4 else 0) else (if j = 266 then 0xc8905146dd5d275383ff616e4b32b506213 else 0))) else (if j < 269 then (if j < 268 then (if j = 267 then 0xcf913272cf5ba5532bff596f4a76bd06e48 else 0) else (if j = 268 then 0xc98f60a6c570a6c37bfc6c2b1b66e7005f5 else 0)) else (if j < 271 then (if j = 269 then 0xc40ec0dab76168042ff866e94c22e5005fa else 0) else (if j < 286 then (if j = 271 then 0xcf51f0cadd63e4744bfe62aceabaca00645 else 0) else (if j = 286 then 0xb352e0069d8e64d577797f25fb2ebe1adc0 else 0)))))) else (if j < 447 then (if j < 296 then (if j < 289 then (if j < 288 then (if j = 287 then 0xc1902006a27ae5e4dbd572a6cbe2f0039e8 else 0) else (if j = 288 then 0xb5137006b38164f59b8978e7cb1aa6199de else 0)) else (if j < 290 then (if j = 289 then 0xa95190066e91e5961b6381626c36c61d59c else 0) else (if j = 290 then 0xc60f8112956f2753f3f16da7fbf70c005d7 else 0))) else (if j < 444 then (if j < 443 then (if j = 296 then 0xa8aaf869eb837ff0eda87013964f2d60ecb else 0) else (if j = 443 then 0x9db2c758f2dca03ce09f904d288fff71514 else 0)) else (if j < 445 then (if j = 444 then 0x98b467dce8e41cbdd464a4c9e813ff778fc else 0) else (if j < 446 then (if j = 445 then 0x9cf3380cdddf9c1d0cb1978cb817ff7590b else 0) else (if j = 446 then 0x9cf2c8449fe19d5d50b5944d783bff7410a else 0))))) else (if j < 503 then (if j < 456 then (if j < 448 then (if j = 447 then 0x9873a73504e71e7ce486924b1873ff7711c else 0) else (if j = 448 then 0x9534b7d8c8ea5bdddc799e49e88fff784f5 else 0)) else (if j < 457 then (if j = 456 then 0x97b3e820d2ea1a0d14ab95cb682bff7a910 else 0) else (if j = 457 then 0x96f4d7a0f2e19bed98929d0a58cfff764eb else 0))) else (if j < 505 then (if j < 504 then (if j = 503 then 0xa2b0e7a4acdc610c5ce77fd07897ff6e52b else 0) else (if j = 504 then 0x9d31f794c2e59f0c60cf828e6883ff73d2f else 0)) else (if j < 506 then (if j = 505 then 0x9c32f758cedf5fed08b58a4d6923ff70507 else 0) else (if j < 507 then (if j = 506 then 0x9cf32728f9db5fcca0c387cdb933ff70508 else 0) else (if j = 507 then 0x9eb294c5b0cb236a114677cee957ff6e132 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 434 then (if j < 172 then (if j < 25 then (if j < 15 then (if j < 12 then (if j < 11 then (if j = 10 then 0x80001632277522787e2f88d6b6f68680633 else 0) else (if j = 11 then 0x8000166e0b7163596dff855756ea8a8322d else 0)) else (if j < 13 then (if j = 12 then 0x80001661b28221797235841596c6998563c else 0) else (if j < 14 then (if j = 13 then 0x80001559b293a218c25484d37732a584e35 else 0) else (if j = 14 then 0x800016fa6273a0c859ea8fd876b6807ce21 else 0)))) else (if j < 19 then (if j < 16 then (if j = 15 then 0x80001639f58de0c8a20d8b9536f69e81624 else 0) else (if j < 18 then (if j = 16 then 0x80001761fa7f9db89a2a8e57465e8b7fa38 else 0) else (if j = 18 then 0x800014157377ec89f664741027d2d58a240 else 0))) else (if j < 20 then (if j = 19 then 0x800013b1e67fac69f5eb699087ead494e35 else 0) else (if j < 23 then (if j = 20 then 0x800013d5f274ecb942276e5027b6db8fe43 else 0) else (if j = 23 then 0x800013d61e91296899e86650482ad39463b else 0))))) else (if j < 88 then (if j < 85 then (if j < 83 then (if j = 25 then 0x800014fe2380276931d66691a7d6c695a41 else 0) else (if j < 84 then (if j = 83 then 0x800015f24b65e648a60f8418174a807f228 else 0) else (if j = 84 then 0x800015e9e46be7d966177b97976a918222e else 0))) else (if j < 86 then (if j = 85 then 0x800016ce1e6ca63941c6831937268a7e61c else 0) else (if j < 87 then (if j = 86 then 0x800017aa146b60d8d60d8a59066a837e636 else 0) else (if j = 87 then 0x8000188a0a7dde794da0891da6e2667720c else 0)))) else (if j < 108 then (if j < 104 then (if j = 88 then 0x800015ddfb8b25082e04825a17c6797920d else 0) else (if j < 106 then (if j = 104 then 0x8037580debf455e449e15d1e4ffd3376d95 else 0) else (if j = 106 then 0x800015099d826d08c2166cd4c7f6c786626 else 0))) else (if j < 110 then (if j = 108 then 0x8000142227832bf915bc649167eadd94236 else 0) else (if j < 111 then (if j = 110 then 0x800015adbf81a808ba1e6c5357fec18863e else 0) else (if j = 111 then 0x800015523a8927480dd1649247f6cb91e41 else 0)))))) else (if j < 373 then (if j < 335 then (if j < 248 then (if j < 206 then (if j = 172 then 0x80086bee76006bd5327d60e694825882687 else 0) else (if j = 206 then 0x8039561162605fdffda257d3d68de5eba2f else 0)) else (if j < 262 then (if j = 248 then 0x803d6cf4b9b466d788f1c8001926a5a5968 else 0) else (if j < 264 then (if j = 262 then 0x803eee68da91a896bd11c7c019f68da3d50 else 0) else (if j = 264 then 0x803c1ffd805ba60399c9c88689ea6f97930 else 0)))) else (if j < 366 then (if j < 336 then (if j = 335 then 0x800167c21d83801ec63890a1477579a01ce else 0) else (if j < 363 then (if j = 336 then 0x800706cdf991801e9a6e8c60d779a1991d9 else 0) else (if j = 363 then 0x800015ba3567a49a55de7a13c81a04a3648 else 0))) else (if j < 368 then (if j = 366 then 0x800017b20155e21aa5f27e9107ba13ace43 else 0) else (if j < 372 then (if j = 368 then 0x800016b1ff5ce34a72117c1217c211a7e50 else 0) else (if j = 372 then 0x803dd492439d5b3ffc6c9b50f75f255a62c else 0))))) else (if j < 427 then (if j < 415 then (if j < 374 then (if j = 373 then 0x803ff47e24add83f909d9a0f675f525ce12 else 0) else (if j < 375 then (if j = 374 then 0x8039a3ce7390d99ffcba9551d7a70262e24 else 0) else (if j = 375 then 0x803ff54a739b95ff1ca1940f1767515e22a else 0))) else (if j < 424 then (if j = 415 then 0x803ff46db6a29e78d693d896f6925a928f2 else 0) else (if j < 426 then (if j = 424 then 0x80001886b6826ba525249d2287eeb255967 else 0) else (if j = 426 then 0x800018de829067b5a12a9ae2c7eaa555d79 else 0)))) else (if j < 430 then (if j < 428 then (if j = 427 then 0x80001986759ee8a4810b9e22f7d6bc5096c else 0) else (if j < 429 then (if j = 428 then 0x800018da889e27540d569c63479eb155d70 else 0) else (if j = 429 then 0x800018be6c80a9b6653698e20816a15857d else 0))) else (if j < 431 then (if j = 430 then 0x8000197a568e6a6581149c22280eb85316e else 0) else (if j < 432 then (if j = 431 then 0x8000186a3b9f2815196b97e2f7beab57d7e else 0) else (if j = 432 then 0x800019423291a6867d3797a228169c57189 else 0))))))) else (if j < 618 then (if j < 454 then (if j < 442 then (if j < 436 then (if j < 435 then (if j = 434 then 0x800019c61c94e665796099a1b7f6ab5797d else 0) else (if j = 435 then 0x80001935e79266f6817994e1980e9b5ad8f else 0)) else (if j < 437 then (if j = 436 then 0x800018ba34b12474358798237786aa57582 else 0) else (if j < 438 then (if j = 437 then 0x8000186629a7e365bd7b94e357b29559593 else 0) else (if j = 438 then 0x80001915e2b023b53d8f94e2b7baa158991 else 0)))) else (if j < 451 then (if j < 449 then (if j = 442 then 0x803da40e5babd2dffcc5934f2777506460e else 0) else (if j < 450 then (if j = 449 then 0x803ff60a20aed5db696c905017bf5e621f2 else 0) else (if j = 450 then 0x803ff4ce76a5d43f38ab8d4f37cf6b5e20e else 0))) else (if j < 452 then (if j = 451 then 0x803ff4aa1bb1d64d8d2c938f47cf60605f4 else 0) else (if j < 453 then (if j = 452 then 0x803ff58e32a51a6decb1915117c34d59614 else 0) else (if j = 453 then 0x803ff4c221a25a5cf541980f47cf3b5ee0c else 0))))) else (if j < 540 then (if j < 537 then (if j < 455 then (if j = 454 then 0x803ff58272a2d16c99648dce37cb6364e08 else 0) else (if j < 536 then (if j = 455 then 0x803ff57e52b110eb9199890f382f75649df else 0) else (if j = 536 then 0x803ff15668ad5ad8a2b8c00f16be4065e90 else 0))) else (if j < 538 then (if j = 537 then 0x80001aae4f8fcfa9c55c8d6188e95ea6d81 else 0) else (if j < 539 then (if j = 538 then 0x80001962168b57695d988fe058957fa258e else 0) else (if j = 539 then 0x80001935f0a357c9296f941f38c974a4586 else 0)))) else (if j < 556 then (if j < 541 then (if j = 540 then 0x8000192657a094b8fd53911ff9056ba4980 else 0) else (if j < 542 then (if j = 541 then 0x800018adce9a19a9919f93def88987a3989 else 0) else (if j = 542 then 0x800017fa1aa09ba8f56d955ee8a183a1d8b else 0))) else (if j < 557 then (if j = 556 then 0x800018521e8c5b49ed6d93dfc87180a298c else 0) else (if j < 559 then (if j = 557 then 0x8000182e669694d9bd78909fe8e17aa5579 else 0) else (if j = 559 then 0x800016e2479e1a79dd69955ee8a984a457c else 0)))))) else (if j < 674 then (if j < 641 then (if j < 638 then (if j < 636 then (if j = 618 then 0x80001922066a1a47a67ba3a963f2006125b else 0) else (if j < 637 then (if j = 636 then 0x80359622324c7ff7913485d303ff9281a1b else 0) else (if j = 637 then 0x8036b67a0c56fff810fd85d243a7ba8161a else 0))) else (if j < 639 then (if j = 638 then 0x8034864a324abff7b92681d374a37d7ee1c else 0) else (if j < 640 then (if j = 639 then 0x803495f23044fff80d3f8454049b6e7f219 else 0) else (if j = 640 then 0x803656a5fb4c7ff8b10680d2943fad7ee1b else 0)))) else (if j < 645 then (if j < 642 then (if j = 641 then 0x8036e5f6054f7ff895218752c3d3a580619 else 0) else (if j < 643 then (if j = 642 then 0x8037b6b200443ff7fd4b83927383c18321a else 0) else (if j = 643 then 0x8038a69dce543ff8ed088611e353db81215 else 0))) else (if j < 671 then (if j = 645 then 0x803626ea1d417ff799447fd34423a380a1b else 0) else (if j < 673 then (if j = 671 then 0x803ff925959bb2e694e04c67eb7df94c640 else 0) else (if j = 673 then 0x80001c12a52863851a38c05e83d64c64a44 else 0))))) else (if j < 705 then (if j < 684 then (if j < 677 then (if j = 674 then 0x80001a12ad422105aa4ab69f64123f67a4f else 0) else (if j < 680 then (if j = 677 then 0x80001b86a62de0f54660bf9ef3ca4363651 else 0) else (if j = 680 then 0x80001d527e1a62d4be6bc3de738e5260a53 else 0))) else (if j < 691 then (if j = 684 then 0x80001f524f026644725ac61da382655fe4a else 0) else (if j < 702 then (if j = 691 then 0x80001716c3649427cea94f5a1aad8d99a7c else 0) else (if j = 702 then 0x8000186e4d7514b76a9c4e9b3aa58f97a79 else 0)))) else (if j < 713 then (if j < 707 then (if j = 705 then 0x80001a25e86bd4f77eae501b6aa99396671 else 0) else (if j < 709 then (if j = 707 then 0x803605aa3156fff7892c89d25397a38361a else 0) else (if j = 709 then 0x803815b1fb547ff859388a51d333c583618 else 0))) else (if j < 714 then (if j = 713 then 0x80001e764e1ce5a39e66c39e23466661655 else 0) else (if j < 718 then (if j = 714 then 0x80068ffe2a0127e46a44bd9e24365a63630 else 0) else (if j = 718 then 0x80001da1fd2c6474a280bb1de3a66662e5f else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 736 16 := by
  decide +kernel


private theorem pass752 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 752 16 := by
  decide +kernel


private theorem pass768 :
    segment (fun k => checkPair 2 oHint uHint (2+k)) 768 13 := by
  decide +kernel


theorem checked : Rows 2 3 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368))))) (append_segment (append_segment (append_segment (append_segment pass384 (append_segment pass400 pass416)) (append_segment pass432 (append_segment pass448 pass464))) (append_segment (append_segment pass480 (append_segment pass496 pass512)) (append_segment pass528 (append_segment pass544 pass560)))) (append_segment (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))) (append_segment (append_segment pass672 (append_segment pass688 pass704)) (append_segment (append_segment pass720 pass736) (append_segment pass752 pass768))))))

end Row002

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
