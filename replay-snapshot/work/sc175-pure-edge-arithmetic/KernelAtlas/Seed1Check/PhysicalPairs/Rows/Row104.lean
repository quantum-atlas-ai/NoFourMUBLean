import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row104

private def oHint (j : Nat) : Nat := (if j < 400 then (if j < 393 then (if j < 389 then (if j < 381 then (if j = 379 then 0x4193d43570ffe594161b53b07b32e318983 else 0) else (if j < 382 then (if j = 381 then 0x4412643d9bffe782d61e4f725ac6c223984 else 0) else (if j = 382 then 0x469063b19dffe333b24e52b42afeb615193 else 0))) else (if j < 391 then (if j = 389 then 0x3f5634456effe3b4fe005aecfb4f141796b else 0) else (if j < 392 then (if j = 391 then 0x3ed4e42995ffe6a3ddf7552e6b17001f56c else 0) else (if j = 392 then 0x3ed5c41d82ffe4d4a5fb5c6bfb53301a94b else 0)))) else (if j < 396 then (if j < 394 then (if j = 393 then 0x409594818bffe65405e759ac4b071e2514e else 0) else (if j < 395 then (if j = 394 then 0x4412b4256dffe3c4662c57303b3aed17174 else 0) else (if j = 395 then 0x4113542d6effe603ea2354afcb5b0616964 else 0))) else (if j < 398 then (if j = 396 then 0x4252e3b195ffe1f4ce27596ffb26ef1397f else 0) else (if j < 399 then (if j = 398 then 0x4ab5fc9c5722fb04174bd191b443bc006ca else 0) else (if j = 399 then 0x4774ccb4870cbc34534cd090445fdd006bb else 0))))) else (if j < 480 then (if j < 477 then (if j < 401 then (if j = 400 then 0x47b4dd448e0d79b4c32acb917477dd006b5 else 0) else (if j < 402 then (if j = 401 then 0x47335ca4b1007b452b32cc5114abcf0ae8e else 0) else (if j = 402 then 0x4433bcd871193954d334cad18477cf006c6 else 0))) else (if j < 478 then (if j = 477 then 0x4cfabd10510d3f341b48df91f3f3ca00692 else 0) else (if j < 479 then (if j = 478 then 0x4f392d8887127a947b10d2935473bf0069b else 0) else (if j = 479 then 0x41f55c8042143c450354d491a44bcd006a9 else 0)))) else (if j < 483 then (if j < 481 then (if j = 480 then 0x44761d184a12faa5233dd0d1f447d2006ae else 0) else (if j < 482 then (if j = 481 then 0x4dfa9d6448207c045313d854a423a90069b else 0) else (if j = 482 then 0x493d0dd42f12bcf4d317dc1483efbb00688 else 0))) else (if j < 485 then (if j < 484 then (if j = 483 then 0x4af72d3cc20079e56efecc9364cfc10b26c else 0) else (if j = 484 then 0x46babd1866007e35432bdbd32427ca07a62 else 0)) else (if j < 486 then (if j = 485 then 0x46b81d6c4e1d38e56705ce150483b20069b else 0) else (if j = 486 then 0x477d5d58310cfff4b324e31483b7c201a6d else 0))))))

private def uHint (j : Nat) : Nat := (if j < 520 then (if j < 421 then (if j < 205 then (if j < 196 then (if j < 143 then (if j < 142 then (if j = 132 then 0x803c5d8f2e005d55324fb5935e05931e675 else 0) else (if j = 142 then 0x800016da4c941469162086688ad56a549f3 else 0)) else (if j < 151 then (if j = 143 then 0x8000164e4392d4999e2d8668fb0162525f1 else 0) else (if j < 172 then (if j = 151 then 0x800016e2479295390a208827facd74531f3 else 0) else (if j = 172 then 0x802f6ffa6d0066a3365ba5dbbccd4834a6f else 0)))) else (if j < 200 then (if j < 197 then (if j = 196 then 0x8000168e5794d2797a2a8528fb295e559e4 else 0) else (if j < 199 then (if j = 197 then 0x8000162a3396d5698a2d8468cb055a5a9e2 else 0) else (if j = 199 then 0x800015be3194d4ca063d84e96b315058ddc else 0))) else (if j < 201 then (if j = 200 then 0x8000162e2694d6f9922885a84ad563599ed else 0) else (if j < 204 then (if j = 201 then 0x800016ae518e92c9aa3087a99aed5f531e7 else 0) else (if j = 204 then 0x800016063e90549a06348728eb2160521ea else 0))))) else (if j < 352 then (if j < 348 then (if j < 307 then (if j = 205 then 0x800017025c9052c9362487e8cad96c52ded else 0) else (if j = 307 then 0x800e5755f08b577ffc969ae3ea39a53ba42 else 0)) else (if j < 349 then (if j = 348 then 0x8010a6d21587990ffc889b646a35b53d222 else 0) else (if j < 350 then (if j = 349 then 0x8011568e3181a0effc16a0259a65d337de4 else 0) else (if j = 350 then 0x800f16c22680a1bffc0aa0a56a71d3319fd else 0)))) else (if j < 386 then (if j < 384 then (if j = 352 then 0x80159662407ca70f04019fa63a3df63e5a7 else 0) else (if j < 385 then (if j = 384 then 0x803ffd29bb729a964df6d06108d6343656f else 0) else (if j = 385 then 0x803ffcd5dd7b97a61601cd2018b65037175 else 0))) else (if j < 387 then (if j = 386 then 0x803ffcd1d17c57365a04c99fe8b26635577 else 0) else (if j < 388 then (if j = 387 then 0x803ffcb5e887d5263dedc8df586e7436983 else 0) else (if j = 388 then 0x803ffcdd9c7c181711fbc9e148865733980 else 0)))))) else (if j < 473 then (if j < 467 then (if j < 464 then (if j < 463 then (if j = 421 then 0x801b280a17a2001aaec09b61ec8dad46d9a else 0) else (if j = 463 then 0x800014fd4f9b243966675c559b06857e5fb else 0)) else (if j < 465 then (if j = 464 then 0x800014a5349da5c9be605b942b2a8b7fdff else 0) else (if j < 466 then (if j = 465 then 0x800014a9259e2569ba7358d45b3a8e7ea06 else 0) else (if j = 466 then 0x803ffcd9f57bd5c60e07cc9ff876653f553 else 0)))) else (if j < 470 then (if j < 468 then (if j = 467 then 0x803ffcbdbd7b1587160dca21384e653d15a else 0) else (if j < 469 then (if j = 468 then 0x803ffccdc38295a709e7cbe12816643d164 else 0) else (if j = 469 then 0x803ffc89ef88d1b6b206c69fc812853e969 else 0))) else (if j < 471 then (if j = 470 then 0x803ffc85ef8192668e23c49f88528d3e15f else 0) else (if j < 472 then (if j = 471 then 0x803ffc76078c51364e07c39e881aa03f96a else 0) else (if j = 472 then 0x803ffc85af8b12c779fdc3e0a8028737983 else 0))))) else (if j < 514 then (if j < 508 then (if j < 474 then (if j = 473 then 0x803ffcc5b57c566729fbc86138366b3cd62 else 0) else (if j < 476 then (if j = 474 then 0x803ffc6ddc9251472de4c31fc7be9f3cd7a else 0) else (if j = 476 then 0x803ffc85dc8651075e05c3a057829048d5b else 0))) else (if j < 509 then (if j = 508 then 0x800015214699246996615c55bb167f7ddfc else 0) else (if j < 513 then (if j = 509 then 0x800014cd179c25d9f66a58945b3e847f20d else 0) else (if j = 513 then 0x800019f5ae4ca7878e45a0e067cac4778e6 else 0)))) else (if j < 517 then (if j < 515 then (if j = 514 then 0x800019e59f51e526ee909fdfb7b6bb76d05 else 0) else (if j < 516 then (if j = 515 then 0x800019e19d4ae8e74e5ca01f97b2d2750f7 else 0) else (if j = 516 then 0x800019cdad466cd7c6079e6017c2e4780d5 else 0))) else (if j < 518 then (if j = 517 then 0x800019cd964b6c176e2ca09f3792de788e9 else 0) else (if j < 519 then (if j = 518 then 0x8000197dbd536c977ded9d1fd796d6790f2 else 0) else (if j = 519 then 0x800019d1894be7073693a0df77b2cf7110a else 0))))))) else (if j < 699 then (if j < 590 then (if j < 547 then (if j < 524 then (if j < 523 then (if j = 520 then 0x80349407ff8358f939238cb4b9fdfc41911 else 0) else (if j = 523 then 0x8035e3d7ff829b09091d8e760a51e9410f5 else 0)) else (if j < 534 then (if j = 524 then 0x803673bbff8b5c58a5048e755a29e243d05 else 0) else (if j < 535 then (if j = 534 then 0x803ffca1ce888c465a8d4f617ab71e73911 else 0) else (if j = 535 then 0x803ffd15f88e8b45da5e4de1ba57207e4ff else 0)))) else (if j < 551 then (if j < 548 then (if j = 547 then 0x803ffd4607830c6616514aa38a1f0a8090b else 0) else (if j < 550 then (if j = 548 then 0x803ffd3248760ac722204a27898efc81cfe else 0) else (if j = 550 then 0x803ffd01f28349e70e604d6389df197dd0d else 0))) else (if j < 552 then (if j = 551 then 0x803ffda1e98908063a7c48a1ea37247ed12 else 0) else (if j < 553 then (if j = 552 then 0x803ffda5ea780ae6b27346640a07047f125 else 0) else (if j = 553 then 0x803ffdae267c06973a4844e549431286d1e else 0))))) else (if j < 598 then (if j < 595 then (if j < 591 then (if j = 590 then 0x800019c59c50aac7a21aa15ff79ad17a8de else 0) else (if j < 594 then (if j = 591 then 0x80001979c34eeec839a89ee0677ae27b0d5 else 0) else (if j = 594 then 0x800019d1a24aeb47a6219d20179ada7c4db else 0))) else (if j < 596 then (if j = 595 then 0x80001a057d4fa7171a8ba1df87a2c47a0ee else 0) else (if j < 597 then (if j = 596 then 0x800019ada454e976e64b9e5f5782c97b0ff else 0) else (if j = 597 then 0x800019bd914facb6d6419a1ec766e37ecf6 else 0)))) else (if j < 672 then (if j < 617 then (if j = 598 then 0x80001a156f492806f6a79e1f37aad5778fa else 0) else (if j < 618 then (if j = 617 then 0x803ff69a7d49f138ed648c6e0bb11d79908 else 0) else (if j = 618 then 0x803ff6b2c368a7a8914e80f0794d4c83d4e else 0))) else (if j < 694 then (if j = 672 then 0x803c940fa51117feb5db7f100789b5ffd7f else 0) else (if j < 695 then (if j = 694 then 0x80089c3801c2a3761a2a959d1bde605951c else 0) else (if j = 695 then 0x80093cc401b5e4d5e630995d7bee4b57123 else 0)))))) else (if j < 764 then (if j < 705 then (if j < 701 then (if j < 700 then (if j = 699 then 0x800bfcb801b422766e3e96dfdbba4652d29 else 0) else (if j = 700 then 0x800f1c8c01b4e2a64e4b96a09b86435352d else 0)) else (if j < 702 then (if j = 701 then 0x80125ccc01b52226364696215b764a4fd2f else 0) else (if j < 703 then (if j = 702 then 0x800a9d8001b661c556549a5fcc1a4c4d914 else 0) else (if j = 703 then 0x800ffd7001a4a3862a4c9a212b9a324e537 else 0)))) else (if j < 724 then (if j < 711 then (if j = 705 then 0x80130d7c01a821361a6599a36b7e3149931 else 0) else (if j < 712 then (if j = 711 then 0x803e0ffd027123d509b7d767a8a5db3395e else 0) else (if j = 712 then 0x803fffdcfc7c6534f987e226f84df432543 else 0))) else (if j < 726 then (if j = 724 then 0x803ff73c04dcde2c21c98d9c6635d1d0174 else 0) else (if j < 763 then (if j = 726 then 0x803ff5c036e01f2ce1ab851b0601d1dc985 else 0) else (if j = 763 then 0x803bdffceb6c636559d5cae938e1cc2ed8d else 0))))) else (if j < 772 then (if j < 769 then (if j < 765 then (if j = 764 then 0x8036bffd2b532245620abfe81961b6329af else 0) else (if j < 768 then (if j = 765 then 0x80366ffd1d5422f57205bd694991b22d1b7 else 0) else (if j = 768 then 0x803ffff0d27d64a5499dd929085deb2ad6b else 0))) else (if j < 770 then (if j = 769 then 0x8039dffd385c61c53de9cd26e91dc935d7c else 0) else (if j < 771 then (if j = 770 then 0x803c8ffd156c224535c7d76728bde72ed68 else 0) else (if j = 771 then 0x803f2ffcfb7aa3f4bda9dc680861fa2e14f else 0)))) else (if j < 775 then (if j < 773 then (if j = 772 then 0x803c5ffce86e630561d4cf6968cde72ad73 else 0) else (if j < 774 then (if j = 773 then 0x803e7ffce977233549b3d968b895fa2456c else 0) else (if j = 774 then 0x803fffe4f47ea4a52182df674806032c965 else 0))) else (if j < 776 then (if j = 775 then 0x803e2ffcfb7a63147dc8d228b865e73256d else 0) else (if j < 777 then (if j = 776 then 0x803bfffd026f6184f9e7cd686891e62dd8d else 0) else (if j = 777 then 0x803fffecb882e21509d9c9ea97cde92b9b0 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 104 oHint uHint (104+k)) 672 7 := by
  decide +kernel


theorem checked : Rows 104 105 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320))))) (append_segment (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400))) (append_segment (append_segment pass416 (append_segment pass432 pass448)) (append_segment pass464 (append_segment pass480 pass496)))) (append_segment (append_segment (append_segment pass512 pass528) (append_segment pass544 (append_segment pass560 pass576))) (append_segment (append_segment pass592 (append_segment pass608 pass624)) (append_segment pass640 (append_segment pass656 pass672))))))

end Row104

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
