import KernelAtlas.Seed1Check.PhysicalPairs.ThresholdBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row299

private def oHint (j : Nat) : Nat := (if j < 475 then (if j < 467 then (if j < 388 then (if j < 386 then (if j < 385 then (if j = 384 then 0x3774e35c01a01e6fd2df66c80ffd27826c6 else 0) else (if j = 385 then 0x3733f3e019a19c7fc2c261075ffd4c81ac5 else 0)) else (if j < 387 then (if j = 386 then 0x3272b2f055981c7ffedb6cc62fb53a836c7 else 0) else (if j = 387 then 0x333273b8459e5bcfdeb268467ffd4285eaf else 0))) else (if j < 421 then (if j < 420 then (if j = 388 then 0x32744368019b9f2fbae66a07efad20802e0 else 0) else (if j = 420 then 0x6ff1398ee83159e84237aa2684586f5bbff else 0)) else (if j < 466 then (if j = 421 then 0x7530c916fe321638367a9ca7f4988459fff else 0) else (if j = 466 then 0x32f0b3644ba21b6fa6c76ac71ffd6578aac else 0)))) else (if j < 471 then (if j < 469 then (if j < 468 then (if j = 467 then 0x2f72936401a15e2f9ee967476ff146736ef else 0) else (if j = 468 then 0x32b1f3e801a41e6f3ed06888effd38792c4 else 0)) else (if j < 470 then (if j = 469 then 0x3030d3ec34a21bff76bd6606fffd5d782ca else 0) else (if j = 470 then 0x2bf002e469995b0ffede6d84dfd969762d5 else 0))) else (if j < 473 then (if j < 472 then (if j = 471 then 0x2c2ea310839b5a6ffebb70c4cffd6b7c2a5 else 0) else (if j = 472 then 0x2af313a4039d9e6fa2e267867ffd247b6fd else 0)) else (if j < 474 then (if j = 473 then 0x2bf1e278279d9e2feef971c6affd2677eda else 0) else (if j = 474 then 0x2bb00384489ddcef72c86f069ffd327cec5 else 0))))) else (if j < 659 then (if j < 651 then (if j < 582 then (if j < 476 then (if j = 475 then 0x27aef2346c999cdfcaf575451ffd38772d7 else 0) else (if j = 476 then 0x2aef332839a29d2f1eec6d070ffd466fae8 else 0)) else (if j < 650 then (if j = 582 then 0x7a854db94659468fc981ded4e5bc1bffdb7 else 0) else (if j = 650 then 0x7e880d71285fcd6e1597cd56761c01fe1ee else 0))) else (if j < 656 then (if j < 653 then (if j = 651 then 0x85065d65545b8acefd70d257557038ffdb7 else 0) else (if j = 653 then 0x86896d15715d486eb997c69736104bffdad else 0)) else (if j < 657 then (if j = 656 then 0x8c8afce98262889e4996b997f61863ffdbc else 0) else (if j = 657 then 0x8fcbccb9886748ced562bb18f59851ffdd6 else 0)))) else (if j < 663 then (if j < 661 then (if j < 660 then (if j = 659 then 0x7a3b3074d29e609ae7e122d78ffdb4941f6 else 0) else (if j = 660 then 0x75bb105ce4a25efa5fff2615efad918e650 else 0)) else (if j < 662 then (if j = 661 then 0x75bbe004dca060baa7f726579fe57d90634 else 0) else (if j = 662 then 0x7aba7164d1991f8a83e51e18dffdb290a05 else 0))) else (if j < 666 then (if j < 664 then (if j = 663 then 0x7f3cb090cb9622bb4bc61e17bffd9ca51dc else 0) else (if j = 664 then 0x783a7130d59c1e6a4fff20d7ffc1a08c63a else 0)) else (if j < 668 then (if j = 666 then 0x75fae0a8fd9f1faa1be821561ffdb992e14 else 0) else (if j < 669 then (if j = 668 then 0x7039900516a7dfda17d22d95bfd9a58ae27 else 0) else (if j = 669 then 0x75fc0024f79ca20aa7d02557effd7c97e12 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 539 then (if j < 362 then (if j < 344 then (if j < 341 then (if j < 340 then (if j = 338 then 0x803ff6926069e25b81439918b804608d382 else 0) else (if j = 340 then 0x803ff80ab65c1ccb6123991698188a8d771 else 0)) else (if j < 342 then (if j = 341 then 0x803ff6120262a56c397e9c98c88c418cf73 else 0) else (if j < 343 then (if j = 342 then 0x803ff7724d4721fc856b9b9748906f87775 else 0) else (if j = 343 then 0x803ff65a945d9d1c4170a19708507e86365 else 0)))) else (if j < 346 then (if j < 345 then (if j = 344 then 0x803ff7ba5c52e09bb168945838088c83398 else 0) else (if j = 345 then 0x803ff696d85d1d9c3d139c97b7dc8486382 else 0)) else (if j < 360 then (if j = 346 then 0x803ff7a2714adc1c0dab9b16d858ad7cb78 else 0) else (if j < 361 then (if j = 360 then 0x80001616c198d39a697a6ea659b4f5b01ba else 0) else (if j = 361 then 0x8000170e8296130a09a96c25a9a500b1dc2 else 0))))) else (if j < 434 then (if j < 366 then (if j < 363 then (if j = 362 then 0x8000161a7f9e572a39796f6589c8e6b4dbd else 0) else (if j = 363 then 0x800014e6b99c976acd6971e619bce7b35af else 0)) else (if j < 368 then (if j = 366 then 0x800016769694555ac96c712549a8edb61b4 else 0) else (if j < 422 then (if j = 368 then 0x800015aa8596965a65b26ee5f998feb35b2 else 0) else (if j = 422 then 0x803ff75dd44de4dc05c595d8a88c7683383 else 0)))) else (if j < 536 then (if j < 460 then (if j = 434 then 0x803cbffccc7898e7d9d0f9da45d5f137a34 else 0) else (if j < 463 then (if j = 460 then 0x800015ea5a981489ea0a6326e915329024d else 0) else (if j = 463 then 0x800016aa7b9e51889e24642699596484e37 else 0))) else (if j < 537 then (if j = 536 then 0x800015f673c2d0b809f59b1b69f45e7a71c else 0) else (if j < 538 then (if j = 537 then 0x803ffc4201561534eb0b50aab7f8efdbdbb else 0) else (if j = 538 then 0x803ffae5d449dd74fb3854ea583cd0e0dab else 0)))))) else (if j < 571 then (if j < 555 then (if j < 541 then (if j < 540 then (if j = 539 then 0x803ffb5197675cf47b0d582ac7d8b6e09ca else 0) else (if j = 540 then 0x803ffbb5fc609b840ade55a907acd5e4dca else 0)) else (if j < 542 then (if j = 541 then 0x803ffa2d6158dfc5a74b5a2b1840c1df99e else 0) else (if j < 554 then (if j = 542 then 0x803ff9b9c85ca3047b0958e92820a4e65cc else 0) else (if j = 554 then 0x803ffaca344919a58efa4f69a850efdbdbb else 0)))) else (if j < 558 then (if j < 556 then (if j = 555 then 0x803ffb12415bd9e4fab2512857ecefdf9d2 else 0) else (if j < 557 then (if j = 556 then 0x803ff8f9db482265bf3255a9f8a4b3df1b9 else 0) else (if j = 557 then 0x803ffa75f54add35a70756e86804fce5192 else 0))) else (if j < 559 then (if j = 558 then 0x803ff9d5fa606124d6ca5867c7e8c8e6dcb else 0) else (if j < 561 then (if j = 559 then 0x803ff879d15063b62b0b5ae8084cd5e519e else 0) else (if j = 561 then 0x803ffa15c8569c362f0c552a5854e0da5ae else 0))))) else (if j < 754 then (if j < 630 then (if j < 573 then (if j = 571 then 0x8036865582ffe215b55e711addf58e691df else 0) else (if j = 573 then 0x8037471976ffe254cd6f6ed9fe39996a1d7 else 0)) else (if j < 631 then (if j = 630 then 0x80001715f4622f8556746323f5faee855b3 else 0) else (if j < 753 then (if j = 631 then 0x800018a1e33cb4f741e86224160af3871a4 else 0) else (if j = 753 then 0x8000157e228da47cc4d45c1dd94e07be162 else 0)))) else (if j < 778 then (if j < 760 then (if j = 754 then 0x80001476418aa27d210c5e1e294dfbc015b else 0) else (if j < 761 then (if j = 760 then 0x8000149e3d7b242e78d3595d0941f7ccd53 else 0) else (if j = 761 then 0x800015924d8c222cecc55c1ec945fabc16c else 0))) else (if j < 780 then (if j = 778 then 0x80001805407b2075c35d6ed7a9fa06a41b4 else 0) else (if j < 782 then (if j = 780 then 0x800017d14e8b21e52f296fd77a120b9edbd else 0) else (if j = 782 then 0x800018a949951fa592db73979a3a1294dc5 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 299 oHint uHint (299+k)) 0 16 := by
  exact threshold_segment 299 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 299 oHint uHint (299+k)) 16 16 := by
  exact threshold_segment 299 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 299 oHint uHint (299+k)) 32 16 := by
  exact threshold_segment 299 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 299 oHint uHint (299+k)) 48 16 := by
  exact threshold_segment 299 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 299 oHint uHint (299+k)) 64 16 := by
  exact threshold_segment 299 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 299 oHint uHint (299+k)) 80 16 := by
  exact threshold_segment 299 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 299 oHint uHint (299+k)) 96 16 := by
  exact threshold_segment 299 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 299 oHint uHint (299+k)) 112 16 := by
  exact threshold_segment 299 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 299 oHint uHint (299+k)) 128 16 := by
  exact threshold_segment 299 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 299 oHint uHint (299+k)) 144 16 := by
  exact threshold_segment 299 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 299 oHint uHint (299+k)) 160 16 := by
  exact threshold_segment 299 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 299 oHint uHint (299+k)) 176 16 := by
  exact threshold_segment 299 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 299 oHint uHint (299+k)) 192 16 := by
  exact threshold_segment 299 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 299 oHint uHint (299+k)) 208 16 := by
  exact threshold_segment 299 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 299 oHint uHint (299+k)) 224 16 := by
  exact threshold_segment 299 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 299 oHint uHint (299+k)) 240 16 := by
  exact threshold_segment 299 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 299 oHint uHint (299+k)) 256 16 := by
  exact threshold_segment 299 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 299 oHint uHint (299+k)) 272 16 := by
  exact threshold_segment 299 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 299 oHint uHint (299+k)) 288 16 := by
  exact threshold_segment 299 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 299 oHint uHint (299+k)) 304 16 := by
  exact threshold_segment 299 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 299 oHint uHint (299+k)) 320 16 := by
  exact threshold_segment 299 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 299 oHint uHint (299+k)) 336 16 := by
  exact threshold_segment 299 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 299 oHint uHint (299+k)) 352 16 := by
  exact threshold_segment 299 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 299 oHint uHint (299+k)) 368 16 := by
  exact threshold_segment 299 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 299 oHint uHint (299+k)) 384 16 := by
  exact threshold_segment 299 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 299 oHint uHint (299+k)) 400 16 := by
  exact threshold_segment 299 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 299 oHint uHint (299+k)) 416 16 := by
  exact threshold_segment 299 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 299 oHint uHint (299+k)) 432 16 := by
  exact threshold_segment 299 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 299 oHint uHint (299+k)) 448 16 := by
  exact threshold_segment 299 oHint uHint 448 16 (by decide) (by decide) (by decide +kernel)


private theorem pass464 :
    segment (fun k => checkPair 299 oHint uHint (299+k)) 464 16 := by
  exact threshold_segment 299 oHint uHint 464 16 (by decide) (by decide) (by decide +kernel)


private theorem pass480 :
    segment (fun k => checkPair 299 oHint uHint (299+k)) 480 4 := by
  exact threshold_segment 299 oHint uHint 480 4 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 299 300 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224)))) (append_segment (append_segment (append_segment (append_segment pass240 pass256) (append_segment pass272 pass288)) (append_segment (append_segment pass304 pass320) (append_segment pass336 pass352))) (append_segment (append_segment (append_segment pass368 pass384) (append_segment pass400 pass416)) (append_segment (append_segment pass432 pass448) (append_segment pass464 pass480)))))

end Row299

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
