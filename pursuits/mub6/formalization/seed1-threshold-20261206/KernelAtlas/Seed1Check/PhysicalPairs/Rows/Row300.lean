import KernelAtlas.Seed1Check.PhysicalPairs.ThresholdBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row300

private def oHint (j : Nat) : Nat := (if j < 582 then (if j < 470 then (if j < 420 then (if j < 386 then (if j < 385 then (if j = 384 then 0x36b3c35028a59b7ffec869854fc0fb8d6f6 else 0) else (if j = 385 then 0x3632b3e43ca6994ffeae64c48fc52e8b2ea else 0)) else (if j < 387 then (if j = 386 then 0x33b1230c7f9d59dffebf70040f511c8d2ea else 0) else (if j < 388 then (if j = 387 then 0x343093dc6da3190ffe946c445f95378e6c4 else 0) else (if j = 388 then 0x31f3036025a1dc1ffecd6d051f70fd8ab08 else 0)))) else (if j < 467 then (if j < 421 then (if j = 420 then 0x70afc9debb339d97c229a1a505042b707ff else 0) else (if j < 466 then (if j = 421 then 0x756f9966d3331a07ce6a95e6a530466c7ff else 0) else (if j = 466 then 0x3070034c63a7587ffeb86dc3afed3a826df else 0))) else (if j < 468 then (if j = 467 then 0x2d71c3541ca6daeffed76a83ffd5187e323 else 0) else (if j < 469 then (if j = 468 then 0x2f7133c413aa5b4fd2bb6b455ffd1682eee else 0) else (if j = 469 then 0x2dafa3f049a798affea76a038fe94880ee9 else 0))))) else (if j < 475 then (if j < 472 then (if j < 471 then (if j = 470 then 0x2d6e9310909d984ffec571c2af6d4a7fef9 else 0) else (if j = 471 then 0x2e6cd354a99f57fffe9a7542ff7d5f842bc else 0)) else (if j < 473 then (if j = 472 then 0x2af133c425a35b0ffebe6bc39fb5198530f else 0) else (if j < 474 then (if j = 473 then 0x2d30728c53a25b7ffedc75045f94fe83707 else 0) else (if j = 474 then 0x29ee73985da399effea372c34fe12b85ed7 else 0)))) else (if j < 578 then (if j < 476 then (if j = 475 then 0x282d825c8c9e9a2ffed478c26fad1f816f8 else 0) else (if j < 577 then (if j = 476 then 0x27ae53184aa81a0faad770834ffd2579313 else 0) else (if j = 577 then 0x72c75d255052cc4ef98ed1d446ac01ff1d7 else 0))) else (if j < 580 then (if j = 578 then 0x7645ad056b5288fffd72d994c6104af91a3 else 0) else (if j < 581 then (if j = 580 then 0x7b882cd17d504adf1d8fcb55969c46ffd94 else 0) else (if j = 581 then 0x77084d4d655f0a3ebd70c9d4065c07ffe06 else 0)))))) else (if j < 657 then (if j < 651 then (if j < 646 then (if j < 583 then (if j = 582 then 0x81883c959255ca0ffd49d11725c058fc595 else 0) else (if j = 583 then 0x80091ce98f5b47ef3176c455a6404fffdbf else 0)) else (if j < 649 then (if j = 646 then 0x7e06fce54f578e6f415ad01745d407ffdd9 else 0) else (if j < 650 then (if j = 649 then 0x7d4bacdd75648dbd5987b49526e415ffe18 else 0) else (if j = 650 then 0x860a4c717b5a0eee9d62c118761036ffdc2 else 0)))) else (if j < 654 then (if j < 652 then (if j = 651 then 0x8ac85c8192570c8fa539c8d9056c63ffd93 else 0) else (if j < 653 then (if j = 652 then 0x8687dc75854fcdaf496bc9d866106affd6b else 0) else (if j = 653 then 0x8b0b4c35ab594b6f1160bd18862473ffd8e else 0))) else (if j < 655 then (if j = 654 then 0x894a7c9d91608c7e8d54ba5815dc4fffdd6 else 0) else (if j < 656 then (if j = 655 then 0x884c8c79a063094e657fb157467059ffdda else 0) else (if j = 656 then 0x900cbc15b35e0b6eb964b0d9163487ffd9d else 0))))) else (if j < 663 then (if j < 660 then (if j < 659 then (if j = 657 then 0x92cd8bf5b7644a9f4139b1d9d5d075ffdb7 else 0) else (if j = 659 then 0x733a808cf2a4de0a0fff27975fa9fe7a619 else 0)) else (if j < 661 then (if j = 660 then 0x707940dd07a7dc9993ff2dd5ef15ca79e72 else 0) else (if j < 662 then (if j = 661 then 0x6ffa107502a61e59bbff2d978f4dc079e55 else 0) else (if j = 662 then 0x7278f198fd9f9cd97fff23d8cf86007522c else 0)))) else (if j < 666 then (if j < 664 then (if j = 663 then 0x753c6060f09edfba3fff1f176fedfe84201 else 0) else (if j < 665 then (if j = 664 then 0x71f861a900a1dc1967ff29580f11e175a5b else 0) else (if j = 665 then 0x6bb7416519a89b590bff2c979f81f36d64a else 0))) else (if j < 668 then (if j = 666 then 0x6e3910f923a51ca933ff27962f7e0277e3d else 0) else (if j < 669 then (if j = 668 then 0x6979500528ae9d4963fb2fd51fb5df74e4e else 0) else (if j = 669 then 0x6d3b302516a49f499fff27578fcdce7ba39 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 540 then (if j < 364 then (if j < 345 then (if j < 341 then (if j < 339 then (if j = 338 then 0x803ab702526da2aab5518115d8e001b1ba8 else 0) else (if j < 340 then (if j = 339 then 0x803c68224a61e06a5d7b7fd4192401b2fb3 else 0) else (if j = 340 then 0x803d084eab5e5daad127821328fc01b4fba else 0))) else (if j < 343 then (if j < 342 then (if j = 341 then 0x803986920468a53b298b83d6493c01af789 else 0) else (if j = 342 then 0x803bf7b2474ce26bbd718454295401ad3ac else 0)) else (if j < 344 then (if j = 343 then 0x803c46b689605e1b89748993c92001ad3a8 else 0) else (if j = 344 then 0x803d180a5356211b2d677dd488ec01abbe0 else 0)))) else (if j < 360 then (if j < 346 then (if j = 345 then 0x803cc6fac65fde6b9d1b851458c401ad7c5 else 0) else (if j < 347 then (if j = 346 then 0x803f47e67249dcabc1a18592693401a6be4 else 0) else (if j = 347 then 0x803ff7eead4c9f7be1238813c8c8489e3b7 else 0))) else (if j < 362 then (if j < 361 then (if j = 360 then 0x8000165eb09ad3ca656c65638a386cce9fc else 0) else (if j = 361 then 0x800017626f98130a0d9d62a30a2c7bd01ff else 0)) else (if j < 363 then (if j = 362 then 0x8000165e6da0976a3d6a65a2ca545ed3dfc else 0) else (if j = 363 then 0x80001516aa9f17dacd5968234a445fd25f1 else 0))))) else (if j < 463 then (if j < 368 then (if j < 365 then (if j = 364 then 0x800016ee489e96f965b262632a2c80ce203 else 0) else (if j < 366 then (if j = 365 then 0x8000165a739956c989bb63a3fa088cca1fd else 0) else (if j = 366 then 0x800016ce8196557acd5d67a26a2c66d51f4 else 0))) else (if j < 422 then (if j < 371 then (if j = 368 then 0x800015e67498d68a65a565634a1c7dd11ee else 0) else (if j = 371 then 0x800015f232a3da59bda664a2fa3873d1df8 else 0)) else (if j < 460 then (if j = 422 then 0x803cc7a1d652252b6dc08095294c01a8fc0 else 0) else (if j = 460 then 0x800015e64d97145a660057658934a4ad6a4 else 0)))) else (if j < 536 then (if j < 520 then (if j = 463 then 0x800016ae6e9e1119221759e56968de9f68d else 0) else (if j < 524 then (if j = 520 then 0x803f70063ff1a918d53985558e175a0519b else 0) else (if j = 524 then 0x803ff29da5f26ac70d7b82163e0327101ad else 0))) else (if j < 538 then (if j < 537 then (if j = 536 then 0x8002b62679c61007ddeb905a0a600191346 else 0) else (if j = 537 then 0x803ecc26125756e4aef03ee6c8d461ffe09 else 0)) else (if j < 539 then (if j = 538 then 0x803ddab9e54d5ee4d71544e6391059ffdf6 else 0) else (if j = 539 then 0x803d5b0dae6a5e8462e647e668bc3cffe18 else 0)))))) else (if j < 571 then (if j < 558 then (if j < 554 then (if j < 541 then (if j = 540 then 0x803ccb520f645d3412b74764a89067ffe15 else 0) else (if j < 542 then (if j = 541 then 0x803dfa09775be125772a4966e91446ffdeb else 0) else (if j = 542 then 0x803c8985df61e3f47edc4a64a8f842ffe15 else 0))) else (if j < 556 then (if j < 555 then (if j = 554 then 0x803f3abe464a1b154ee13d65c92865ffe08 else 0) else (if j = 555 then 0x803e2ae6545ddb74d293412438c86fffe1e else 0)) else (if j < 557 then (if j = 556 then 0x803e58eded4b23958f1144a5d97839ffe04 else 0) else (if j = 557 then 0x803d5a360a4f5e8586e448a448d090ffddd else 0)))) else (if j < 561 then (if j < 559 then (if j = 558 then 0x803c999e0f64a234d2a34a6368c463ffe14 else 0) else (if j < 560 then (if j = 559 then 0x803d685de854a495fee74be3e9186effde8 else 0) else (if j = 560 then 0x803f990e4f46206616ce4064796465ffe02 else 0))) else (if j < 569 then (if j < 568 then (if j = 561 then 0x803f4a0ddb575d95e6f44266793050ffdfd else 0) else (if j = 568 then 0x803735a9ceffe285d12e6a17de413876e39 else 0)) else (if j < 570 then (if j = 569 then 0x8037e65995ffe045bd646a57ee7d487561f else 0) else (if j = 570 then 0x803586b59bffe2e4796f6c58bdd51083a33 else 0))))) else (if j < 760 then (if j < 630 then (if j < 572 then (if j = 571 then 0x8036b64d8bffe2b585586b58cdf9337be28 else 0) else (if j < 573 then (if j = 572 then 0x803716cd80ffe0e4a19a6cd80e41357ba1e else 0) else (if j = 573 then 0x803767017effe314a9696957de393b7d223 else 0))) else (if j < 753 then (if j < 631 then (if j = 630 then 0x8000171df2603074e68a65e415ef0f7cda9 else 0) else (if j = 631 then 0x800018d1e1383616d9f864a416030f7eda2 else 0)) else (if j < 754 then (if j = 753 then 0x8000153e228ca4cd68ba501bd9c9ced616f else 0) else (if j = 754 then 0x800014264289629dd4f5519c09cdbdd9569 else 0)))) else (if j < 778 then (if j < 761 then (if j = 760 then 0x800014564279647f2cb74c9af9cdb8e695e else 0) else (if j < 762 then (if j = 761 then 0x800015564d8a624da0ab4f9ca9c5bad597b else 0) else (if j = 762 then 0x8000145a587de0def8d34e9c49a9d7dfd46 else 0))) else (if j < 781 then (if j < 780 then (if j = 778 then 0x80001819347a60757b7867147a89ccb35df else 0) else (if j = 780 then 0x800017e9438ba1e4df4168544aa1d2ad1eb else 0)) else (if j < 782 then (if j = 781 then 0x800018d932899e05e31a6c54da9ddca69e6 else 0) else (if j = 782 then 0x800018c13f965fb546ec6d548abddda15f3 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 300 oHint uHint (300+k)) 0 16 := by
  exact threshold_segment 300 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 300 oHint uHint (300+k)) 16 16 := by
  exact threshold_segment 300 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 300 oHint uHint (300+k)) 32 16 := by
  exact threshold_segment 300 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 300 oHint uHint (300+k)) 48 16 := by
  exact threshold_segment 300 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 300 oHint uHint (300+k)) 64 16 := by
  exact threshold_segment 300 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 300 oHint uHint (300+k)) 80 16 := by
  exact threshold_segment 300 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 300 oHint uHint (300+k)) 96 16 := by
  exact threshold_segment 300 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 300 oHint uHint (300+k)) 112 16 := by
  exact threshold_segment 300 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 300 oHint uHint (300+k)) 128 16 := by
  exact threshold_segment 300 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 300 oHint uHint (300+k)) 144 16 := by
  exact threshold_segment 300 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 300 oHint uHint (300+k)) 160 16 := by
  exact threshold_segment 300 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 300 oHint uHint (300+k)) 176 16 := by
  exact threshold_segment 300 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 300 oHint uHint (300+k)) 192 16 := by
  exact threshold_segment 300 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 300 oHint uHint (300+k)) 208 16 := by
  exact threshold_segment 300 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 300 oHint uHint (300+k)) 224 16 := by
  exact threshold_segment 300 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 300 oHint uHint (300+k)) 240 16 := by
  exact threshold_segment 300 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 300 oHint uHint (300+k)) 256 16 := by
  exact threshold_segment 300 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 300 oHint uHint (300+k)) 272 16 := by
  exact threshold_segment 300 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 300 oHint uHint (300+k)) 288 16 := by
  exact threshold_segment 300 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 300 oHint uHint (300+k)) 304 16 := by
  exact threshold_segment 300 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 300 oHint uHint (300+k)) 320 16 := by
  exact threshold_segment 300 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 300 oHint uHint (300+k)) 336 16 := by
  exact threshold_segment 300 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 300 oHint uHint (300+k)) 352 16 := by
  exact threshold_segment 300 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 300 oHint uHint (300+k)) 368 16 := by
  exact threshold_segment 300 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 300 oHint uHint (300+k)) 384 16 := by
  exact threshold_segment 300 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 300 oHint uHint (300+k)) 400 16 := by
  exact threshold_segment 300 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 300 oHint uHint (300+k)) 416 16 := by
  exact threshold_segment 300 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 300 oHint uHint (300+k)) 432 16 := by
  exact threshold_segment 300 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 300 oHint uHint (300+k)) 448 16 := by
  exact threshold_segment 300 oHint uHint 448 16 (by decide) (by decide) (by decide +kernel)


private theorem pass464 :
    segment (fun k => checkPair 300 oHint uHint (300+k)) 464 16 := by
  exact threshold_segment 300 oHint uHint 464 16 (by decide) (by decide) (by decide +kernel)


private theorem pass480 :
    segment (fun k => checkPair 300 oHint uHint (300+k)) 480 3 := by
  exact threshold_segment 300 oHint uHint 480 3 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 300 301 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224)))) (append_segment (append_segment (append_segment (append_segment pass240 pass256) (append_segment pass272 pass288)) (append_segment (append_segment pass304 pass320) (append_segment pass336 pass352))) (append_segment (append_segment (append_segment pass368 pass384) (append_segment pass400 pass416)) (append_segment (append_segment pass432 pass448) (append_segment pass464 pass480)))))

end Row300

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
