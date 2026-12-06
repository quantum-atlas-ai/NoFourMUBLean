import KernelAtlas.Seed1Check.PhysicalPairs.ThresholdBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row291

private def oHint (j : Nat) : Nat := (if j < 585 then (if j < 511 then (if j < 464 then (if j < 461 then (if j < 460 then (if j = 458 then 0x7bb384f88699595ffe3a77481e6601885ea else 0) else (if j = 460 then 0x81f354f0a694da0ffe258245fe92347d9cc else 0)) else (if j < 463 then (if j = 461 then 0x7b338550729cda2ffe207b477ec6157f9d9 else 0) else (if j = 463 then 0x8172d58caa9a576ffe0e7e467eae437ddbd else 0))) else (if j < 508 then (if j < 465 then (if j = 464 then 0x7fb2f4a0a89499cffe3b80874e462080dd9 else 0) else (if j = 465 then 0x7e32f51c8c9758fffe3981472e6e42785ce else 0)) else (if j < 509 then (if j = 508 then 0x81b345589b9518effe267cc69e622a815de else 0) else (if j < 510 then (if j = 509 then 0x7e7334f87e921a8ffe4e7f878e12287c1f0 else 0) else (if j = 510 then 0x7776e66c71aa568ffddf7903af71ef7ca26 else 0))))) else (if j < 516 then (if j < 513 then (if j < 512 then (if j = 511 then 0xcd2b9d65796bca6f68fbbd1386848dffda3 else 0) else (if j = 512 then 0xc8ed9df558710a5ea117bcd196e853ffde1 else 0)) else (if j < 514 then (if j = 513 then 0xceab0d3580648cef0d0ebe949688afffd6a else 0) else (if j < 515 then (if j = 514 then 0xd56c1d79765ecd8f4107c7140658d2ffd3a else 0) else (if j = 515 then 0xd82e0dc5585fcb5fa917d252267496ffd5f else 0)))) else (if j < 518 then (if j < 517 then (if j = 516 then 0xcbed5d9d5663cdbe653dc213b6d46effd95 else 0) else (if j = 517 then 0xd22d9d9155658d5f70fecdd4262071ffd8b else 0)) else (if j < 519 then (if j = 518 then 0xd02e9df94e6a0bdf090ac8d2765c61ffdb9 else 0) else (if j < 584 then (if j = 519 then 0xdbee8d9d535a8c7ffd15da92565ccff9523 else 0) else (if j = 584 then 0xbae84bb5a07bca9ffcd8a85656bcd5ecdc1 else 0)))))) else (if j < 595 then (if j < 590 then (if j < 587 then (if j < 586 then (if j = 585 then 0xc4696c79976cce3f30e6ad5666a0b0ffd8c else 0) else (if j = 586 then 0xc6ea6ce17f720a9f94f0b695368083ffdad else 0)) else (if j < 588 then (if j = 587 then 0xb8e87be58783456ffd18aa1676b0c5ea5d5 else 0) else (if j < 589 then (if j = 588 then 0xc36c4d65597609ef190db71366dc50ffde2 else 0) else (if j = 589 then 0xc8e97cc59868d0aef0ccb296b63cc9ffd72 else 0)))) else (if j < 592 then (if j < 591 then (if j = 590 then 0xc92aacd97d6ad04f0cd8bad7460499ffd86 else 0) else (if j = 591 then 0xc8ecad69596e0d8eecfebf54d6585dffdbf else 0)) else (if j < 593 then (if j = 592 then 0xc4a97cd1996793cdf0daad189608adffd92 else 0) else (if j < 594 then (if j = 593 then 0xc32b9d3d70794d4f10c0b1d4a66865ffdec else 0) else (if j = 594 then 0xc62abced7e62118de52cb3979688a1ffd74 else 0))))) else (if j < 641 then (if j < 597 then (if j < 596 then (if j = 595 then 0xcb6aaced806391cea4f0bcd7b600b7ffd59 else 0) else (if j = 596 then 0xd0ac3d5175654e8f54e3c39575f8a6ffd75 else 0)) else (if j < 598 then (if j = 597 then 0xca2d2d516160d15e112cbd16c65c8effd79 else 0) else (if j < 633 then (if j = 598 then 0xd1ad2d616157906e8142c6961684c2ffd21 else 0) else (if j = 633 then 0x4da4b67c7ced185872a17792dad0ab613ff else 0)))) else (if j < 707 then (if j < 643 then (if j = 641 then 0x3e10110ce9bd575953ff42560f4dc06b26f else 0) else (if j = 643 then 0x3f8fa16ceab5d77953ff3c572f6dcd6ea51 else 0)) else (if j < 708 then (if j = 707 then 0x410e70391cbe18e8dfff42942f7d9271a94 else 0) else (if j < 709 then (if j = 708 then 0x440c10b508b418b94fff3715cfe5c378a43 else 0) else (if j = 709 then 0x440cd00507b91ac963f641d59f6da57665f else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 440 then (if j < 361 then (if j < 302 then (if j < 297 then (if j < 295 then (if j < 294 then (if j = 293 then 0x80001bc94161a516266bc31595fac35360b else 0) else (if j = 294 then 0x80001c098a656ad4521bc25555feab56a1f else 0)) else (if j < 296 then (if j = 295 then 0x80001c196764af9519bcc15505f2a657e2d else 0) else (if j = 296 then 0x80001bd1ab6c3153f998be94c6129f59238 else 0))) else (if j < 299 then (if j < 298 then (if j = 297 then 0x80001b09b57aafc4e963b895d676875f225 else 0) else (if j = 298 then 0x80001aa58778286631dab7d6668aa15c209 else 0)) else (if j < 300 then (if j = 299 then 0x80001b09946922b65244be164642b157e03 else 0) else (if j < 301 then (if j = 300 then 0x80001a596370d7e84eb3bdd6a65ad1535e7 else 0) else (if j = 301 then 0x80001b398c65a8c55e29bc95b62ab956617 else 0))))) else (if j < 332 then (if j < 304 then (if j < 303 then (if j = 302 then 0x80001b9d71589f166eb8c315b5f6ce52201 else 0) else (if j = 303 then 0x80001c35784d6975764dc494f5cac25321d else 0)) else (if j < 305 then (if j = 304 then 0x80001b4dc864acf53db0bd9586369a5ae22 else 0) else (if j = 305 then 0x80001a35936be1373650b856a672bd57dfc else 0))) else (if j < 334 then (if j < 333 then (if j = 332 then 0x80001b85905f6aa651cec055a61aa159e18 else 0) else (if j = 333 then 0x80001a716e6f2198021eba96a672b5595f5 else 0)) else (if j < 335 then (if j = 334 then 0x80001ac5966028f70de4bad5f646b059610 else 0) else (if j < 360 then (if j = 335 then 0x80001ad982611af84a83c0967632c2551f2 else 0) else (if j = 360 then 0x803ff6e35054593bd111a0d0e76da66e727 else 0)))))) else (if j < 370 then (if j < 365 then (if j < 363 then (if j < 362 then (if j = 361 then 0x803ff7cb0e4c591b45619b51174db86774d else 0) else (if j = 362 then 0x803ff686fe5f1e9b411e9d9297298a6fb41 else 0)) else (if j < 364 then (if j = 363 then 0x803ff53b30585e4c7113a552377d7d6e727 else 0) else (if j = 364 then 0x803ff76ac25f9d8a596e9b522745947133d else 0))) else (if j < 367 then (if j < 366 then (if j = 365 then 0x803ff70ae3531bdb5174a2d0f7b98d7171c else 0) else (if j = 366 then 0x803ff6cf28439c9c35339d12075da464752 else 0)) else (if j < 368 then (if j = 367 then 0x803ff882c9429eeb2549999157a5907173b else 0) else (if j < 369 then (if j = 368 then 0x803ff5f6e9485d3c418aa2d1e7998d65742 else 0) else (if j = 369 then 0x803ff7ba973f5dbb6dbd9d5177c59368743 else 0))))) else (if j < 378 then (if j < 376 then (if j < 371 then (if j = 370 then 0x803ff76a4756a12a81cb9a1307997a6e746 else 0) else (if j = 371 then 0x803ff5ea8666224b05789f13a759647233e else 0)) else (if j < 377 then (if j = 376 then 0x803ff716c04ee20b992d9e1247c15b78f2b else 0) else (if j = 377 then 0x803ff7fa884f210a9d7d9bd1d7e1657a324 else 0))) else (if j < 399 then (if j < 398 then (if j = 378 then 0x803ff5f6824e61dbadb69bd2e7ed3e76b47 else 0) else (if j = 398 then 0x803e6fb5139f1306eda1ffd5652e4a34e43 else 0)) else (if j < 400 then (if j = 399 then 0x803d9ffd597d56176182ff1565662b3a240 else 0) else (if j < 401 then (if j = 400 then 0x803c7ffd43755b672970fc56a57a1839e44 else 0) else (if j = 401 then 0x803b6ffd77625a181964f4d6e5b9ff4064b else 0))))))) else (if j < 551 then (if j < 486 then (if j < 480 then (if j < 478 then (if j < 477 then (if j = 440 then 0x800017cd149c1f3aa5eb739f79ea49b9497 else 0) else (if j = 477 then 0x803e6ffd108b1467b59afad6755a2d3aa3e else 0)) else (if j < 479 then (if j = 478 then 0x803e1ff914889756d1abffd6355e2d36e3d else 0) else (if j = 479 then 0x803dbffd1b909197fd95fbd5e5562f3425c else 0))) else (if j < 482 then (if j < 481 then (if j = 480 then 0x803c5ffd0a819977dd6df81745721a37255 else 0) else (if j = 481 then 0x803f4fa8e4a5d31691ceffd6152a4533a43 else 0)) else (if j < 483 then (if j = 482 then 0x803e0ffcc98f17c75db0f9d7955e2236a49 else 0) else (if j < 484 then (if j = 483 then 0x803beffd516bd807b59cf716e5ba053c24e else 0) else (if j = 484 then 0x803cbffd1e7e545831a2f4574596113b653 else 0))))) else (if j < 535 then (if j < 532 then (if j < 531 then (if j = 486 then 0x803f9ffcf59c4fb785c7fbd665362b36e56 else 0) else (if j = 531 then 0x803d50fa17e1acd8bd2e9c95ad3bff038e3 else 0)) else (if j < 533 then (if j = 532 then 0x803d324d7ce32f67998c9c161d0bff038e3 else 0) else (if j = 533 then 0x803c910dbbe26d98b9769c162d03ff030eb else 0))) else (if j < 544 then (if j < 536 then (if j = 535 then 0x803ff2adabec6bf7356f99148e07f9004e0 else 0) else (if j = 536 then 0x803ff0d15ef4f0e7dd988fd63db7cf0a8fb else 0)) else (if j < 546 then (if j = 544 then 0x803da29925e5b158717198171cefff004f6 else 0) else (if j < 548 then (if j = 546 then 0x803d939d5ee26eb8094898963d4ff6004f6 else 0) else (if j = 548 then 0x803f65dc7be7af352e329715cd67ff028e3 else 0)))))) else (if j < 570 then (if j < 564 then (if j < 562 then (if j < 553 then (if j = 551 then 0x803f04d52fe6ea56f9a09494ee03ee004f5 else 0) else (if j = 553 then 0x803ff6a065e9eb05e22391d57de7ed018f5 else 0)) else (if j < 563 then (if j = 562 then 0x803ffb0deb519ad47b3f672c77a949c5d4a else 0) else (if j = 563 then 0x803ff8f55865e0d5db4e6cece80138c193f else 0))) else (if j < 566 then (if j < 565 then (if j = 564 then 0x803ff8a9ea42e275676168ab883143c4d40 else 0) else (if j = 565 then 0x803ff915e56020751b0868ab97f531c3165 else 0)) else (if j < 567 then (if j = 566 then 0x803ff76de356a216bb176baa682d58c2d3e else 0) else (if j < 569 then (if j = 567 then 0x803ffbb2545994b4aae062abb7795ac4566 else 0) else (if j = 569 then 0x803ffa25db6199f5cb0269aba79d5ec4145 else 0))))) else (if j < 632 then (if j < 572 then (if j < 571 then (if j = 570 then 0x803ff8898866e6341f506d2b97ed15c9d58 else 0) else (if j = 571 then 0x803ff8e97f77e13566f96e2b87a133c6159 else 0)) else (if j < 573 then (if j = 572 then 0x803ffa118b5edfd4a74e6d6be79145cad33 else 0) else (if j < 574 then (if j = 573 then 0x803ffabdd3725d73c6ea69ebe75d2cc7971 else 0) else (if j = 574 then 0x803ff9fe3d561e940efb62aab7ad31ced6b else 0)))) else (if j < 758 then (if j < 744 then (if j = 632 then 0x8000169a33adc7484aeb946959f15788d26 else 0) else (if j = 744 then 0x8000196503829ff37bb77c155a26889855a else 0)) else (if j < 777 then (if j = 758 then 0x8000194d06891e541b917d95ea328497d4e else 0) else (if j < 779 then (if j = 777 then 0x80001722e379a1a8a12f76e1086b964c936 else 0) else (if j = 779 then 0x800015421c84e1ad2d1b651e392261b7502 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 291 oHint uHint (291+k)) 0 16 := by
  exact threshold_segment 291 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 291 oHint uHint (291+k)) 16 16 := by
  exact threshold_segment 291 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 291 oHint uHint (291+k)) 32 16 := by
  exact threshold_segment 291 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 291 oHint uHint (291+k)) 48 16 := by
  exact threshold_segment 291 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 291 oHint uHint (291+k)) 64 16 := by
  exact threshold_segment 291 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 291 oHint uHint (291+k)) 80 16 := by
  exact threshold_segment 291 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 291 oHint uHint (291+k)) 96 16 := by
  exact threshold_segment 291 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 291 oHint uHint (291+k)) 112 16 := by
  exact threshold_segment 291 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 291 oHint uHint (291+k)) 128 16 := by
  exact threshold_segment 291 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 291 oHint uHint (291+k)) 144 16 := by
  exact threshold_segment 291 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 291 oHint uHint (291+k)) 160 16 := by
  exact threshold_segment 291 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 291 oHint uHint (291+k)) 176 16 := by
  exact threshold_segment 291 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 291 oHint uHint (291+k)) 192 16 := by
  exact threshold_segment 291 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 291 oHint uHint (291+k)) 208 16 := by
  exact threshold_segment 291 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 291 oHint uHint (291+k)) 224 16 := by
  exact threshold_segment 291 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 291 oHint uHint (291+k)) 240 16 := by
  exact threshold_segment 291 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 291 oHint uHint (291+k)) 256 16 := by
  exact threshold_segment 291 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 291 oHint uHint (291+k)) 272 16 := by
  exact threshold_segment 291 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 291 oHint uHint (291+k)) 288 16 := by
  exact threshold_segment 291 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 291 oHint uHint (291+k)) 304 16 := by
  exact threshold_segment 291 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 291 oHint uHint (291+k)) 320 16 := by
  exact threshold_segment 291 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 291 oHint uHint (291+k)) 336 16 := by
  exact threshold_segment 291 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 291 oHint uHint (291+k)) 352 16 := by
  exact threshold_segment 291 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 291 oHint uHint (291+k)) 368 16 := by
  exact threshold_segment 291 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 291 oHint uHint (291+k)) 384 16 := by
  exact threshold_segment 291 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 291 oHint uHint (291+k)) 400 16 := by
  exact threshold_segment 291 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 291 oHint uHint (291+k)) 416 16 := by
  exact threshold_segment 291 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 291 oHint uHint (291+k)) 432 16 := by
  exact threshold_segment 291 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 291 oHint uHint (291+k)) 448 16 := by
  exact threshold_segment 291 oHint uHint 448 16 (by decide) (by decide) (by decide +kernel)


private theorem pass464 :
    segment (fun k => checkPair 291 oHint uHint (291+k)) 464 16 := by
  exact threshold_segment 291 oHint uHint 464 16 (by decide) (by decide) (by decide +kernel)


private theorem pass480 :
    segment (fun k => checkPair 291 oHint uHint (291+k)) 480 12 := by
  exact threshold_segment 291 oHint uHint 480 12 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 291 292 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224)))) (append_segment (append_segment (append_segment (append_segment pass240 pass256) (append_segment pass272 pass288)) (append_segment (append_segment pass304 pass320) (append_segment pass336 pass352))) (append_segment (append_segment (append_segment pass368 pass384) (append_segment pass400 pass416)) (append_segment (append_segment pass432 pass448) (append_segment pass464 pass480)))))

end Row291

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
