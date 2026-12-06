import KernelAtlas.Seed1Check.PhysicalPairs.ThresholdBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row292

private def oHint (j : Nat) : Nat := (if j < 497 then (if j < 492 then (if j < 489 then (if j < 488 then (if j = 487 then 0xbf16dffd3993954abc88ba52636202deda3 else 0) else (if j = 488 then 0xbf165ffd4191d65af06cc28fd3aa10e0586 else 0)) else (if j < 490 then (if j = 489 then 0xc2d6affd2092163b8867c4916385e8e258d else 0) else (if j < 491 then (if j = 490 then 0xbed81ffd2689189af881b71213e1f1e159c else 0) else (if j = 491 then 0xc5d69ffd079317ebfc45cc0f7381eee5d7d else 0)))) else (if j < 494 then (if j < 493 then (if j = 492 then 0xca161ffd0d9215dbd070d48ec361f7e755f else 0) else (if j = 493 then 0xc417dffd1887582b488ac31083d9f2e4d79 else 0)) else (if j < 495 then (if j = 494 then 0xca979ffcef91561bb493ca119329eae617c else 0) else (if j < 496 then (if j = 495 then 0xc598bffd158ed62b3097c211933dfee398e else 0) else (if j = 496 then 0xc3186ffd248c15ca84c3ba12937207e1d8e else 0))))) else (if j < 502 then (if j < 499 then (if j < 498 then (if j = 497 then 0xc7d7dffd118b577b8080cc8ec38a05e7168 else 0) else (if j = 498 then 0xc8d90ffce38818ec107ec691f399cae6986 else 0)) else (if j < 500 then (if j = 499 then 0xc6d98ffcfa87174b4cb5bd136379dde4d91 else 0) else (if j < 501 then (if j = 500 then 0xce19affcd58b972c5889ced0e319dae9d7a else 0) else (if j = 501 then 0xc619cffcf682d95b7c9cc05163c5e6e5d84 else 0)))) else (if j < 763 then (if j < 711 then (if j = 502 then 0xcd198ffce48816cba0bccb91734dece7169 else 0) else (if j = 711 then 0xb8c727ba7c6bfff57487cfa616da9464874 else 0)) else (if j < 768 then (if j = 763 then 0xc0c777a6906fbff64838dda3e642a56247c else 0) else (if j < 775 then (if j = 768 then 0xbb8727ead15dfff63035d627464a9a5bc88 else 0) else (if j = 775 then 0xc0c9d7926c6bbff5e489d125d6569f6807b else 0))))))

private def uHint (j : Nat) : Nat := (if j < 575 then (if j < 513 then (if j < 335 then (if j < 321 then (if j < 306 then (if j = 300 then 0x803c556176a0c13ffea1d6d455aac45b5c6 else 0) else (if j < 320 then (if j = 306 then 0x8036d551b0a3c01fda7ac8d6f5b6b5609cc else 0) else (if j = 320 then 0x803ae876dd6a657006fd52f196b96398a25 else 0))) else (if j < 326 then (if j = 321 then 0x803b287ad568678006eb557056b95b9a630 else 0) else (if j < 333 then (if j = 326 then 0x8039e85eda706000074a4d2fc6217d97a69 else 0) else (if j = 333 then 0x803f95bd3399405ffefae1926582c4551dd else 0)))) else (if j < 357 then (if j < 336 then (if j = 335 then 0x803b4609a598c01f8e96cf5525fabc589d7 else 0) else (if j < 351 then (if j = 336 then 0x803616058196401edaf3ca555582af625eb else 0) else (if j = 351 then 0x8004d68a89890c8ffcec9166272d5cab18f else 0))) else (if j < 425 then (if j = 357 then 0x8000163e929057dec0728668882d88a4546 else 0) else (if j < 429 then (if j = 425 then 0x803ff7ca4030e656fee97057cb5cf29ae95 else 0) else (if j = 429 then 0x803ff79a003965e76b0072565b090d96ead else 0))))) else (if j < 565 then (if j < 562 then (if j < 515 then (if j = 513 then 0x803ff7523d4eba98dcd16a101b8525da5f8 else 0) else (if j < 517 then (if j = 515 then 0x803ff8222f51b80848ed6b509af558d3df3 else 0) else (if j = 517 then 0x803ff7d2385ef87a64356ed26add3bd79e1 else 0))) else (if j < 563 then (if j = 562 then 0x803ff2aebcafa7f4e61f21e55d018c92214 else 0) else (if j < 564 then (if j = 563 then 0x803ff1daa6b3e9a57e192426ed296e8fe10 else 0) else (if j = 564 then 0x803ff1e6ceac6765f6122d25bccd7a8ba1c else 0)))) else (if j < 570 then (if j < 567 then (if j = 565 then 0x803ff21adcb0e875ade625675cbd768c625 else 0) else (if j < 568 then (if j = 567 then 0x803ff2a717a6a605a5d921a73c799f8ce1e else 0) else (if j = 568 then 0x803ff1ef1ba7270661c22b28bc198986627 else 0))) else (if j < 572 then (if j < 571 then (if j = 570 then 0x803ff25288c02a048e1e2625fd255c91a21 else 0) else (if j = 571 then 0x803ff1e6b3b6ea9555f823e81cc16d8fa1b else 0)) else (if j < 573 then (if j = 572 then 0x803ff26e8eb5e9c4a63925e5bd017b92e0d else 0) else (if j = 573 then 0x803ff2c2adb96a7459fd1d66ccdd7894e21 else 0)))))) else (if j < 682 then (if j < 658 then (if j < 595 then (if j < 576 then (if j = 575 then 0x803db725407a9c94efff5b50396549b631b else 0) else (if j < 592 then (if j = 576 then 0x803e66e9497c1ed467ff5f8e49cd3bb8f11 else 0) else (if j = 592 then 0x803ff68e406af40b585976d2fab906d6df8 else 0))) else (if j < 596 then (if j = 595 then 0x803ff82e0857fa18e4b16a928b2d28d29fe else 0) else (if j < 597 then (if j = 596 then 0x803ff7da3860b9e934616ad20b052bda5f0 else 0) else (if j = 597 then 0x803ff7025c53f6ea788575928ab525d79e2 else 0)))) else (if j < 676 then (if j < 672 then (if j = 658 then 0x803ff6993b68e626677c6f136929609b2fa else 0) else (if j < 675 then (if j = 672 then 0x80001521da65a71a12545ba1f5f655ab5f6 else 0) else (if j = 675 then 0x800015b99d6ba6e9fe5d5fa245ee52aa9e9 else 0))) else (if j < 679 then (if j < 678 then (if j = 676 then 0x800015b1a56d2709ca5c622206023fab9ef else 0) else (if j = 678 then 0x8000191cdf71a6c88a8e6663f68203acdd9 else 0)) else (if j < 680 then (if j = 679 then 0x80001781296fa759527764a3361e27ab5e5 else 0) else (if j = 680 then 0x80001a8cb66d6637baae6c245699dab09d4 else 0))))) else (if j < 714 then (if j < 686 then (if j < 684 then (if j = 682 then 0x8000167d6270e709a669666275f63aaa9e3 else 0) else (if j < 685 then (if j = 684 then 0x80001cec245f694772c470a4c675cbb81ba else 0) else (if j = 685 then 0x800018b8e56f6788d28d6be3a61a09ac9df else 0))) else (if j < 687 then (if j = 686 then 0x80001950d96f67187a916fa4060e0aa95d8 else 0) else (if j < 713 then (if j = 687 then 0x800017712b71e72936796d22c5ee21aa9df else 0) else (if j = 713 then 0x80001eb0265a2845dedc7765e66db1b41b9 else 0)))) else (if j < 717 then (if j < 715 then (if j = 714 then 0x80073ffc632f2ba652a582a465e9cdaf1bc else 0) else (if j < 716 then (if j = 715 then 0x80001bf47a6326f75ec673e5162dcbb01d6 else 0) else (if j = 716 then 0x80001b686365e8a7e2b772a50615e1af1d0 else 0))) else (if j < 719 then (if j < 718 then (if j = 717 then 0x80001d24365b69672ec07765d5d1daad9d0 else 0) else (if j = 718 then 0x80035fe80141a9a662e07d6605f5b0b1dc8 else 0)) else (if j < 723 then (if j = 719 then 0x80001c58b74da70752c477279545e29d20f else 0) else (if j = 723 then 0x8007effc57356a964aa982663581d0a31e6 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 292 oHint uHint (292+k)) 0 16 := by
  exact threshold_segment 292 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 292 oHint uHint (292+k)) 16 16 := by
  exact threshold_segment 292 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 292 oHint uHint (292+k)) 32 16 := by
  exact threshold_segment 292 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 292 oHint uHint (292+k)) 48 16 := by
  exact threshold_segment 292 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 292 oHint uHint (292+k)) 64 16 := by
  exact threshold_segment 292 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 292 oHint uHint (292+k)) 80 16 := by
  exact threshold_segment 292 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 292 oHint uHint (292+k)) 96 16 := by
  exact threshold_segment 292 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 292 oHint uHint (292+k)) 112 16 := by
  exact threshold_segment 292 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 292 oHint uHint (292+k)) 128 16 := by
  exact threshold_segment 292 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 292 oHint uHint (292+k)) 144 16 := by
  exact threshold_segment 292 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 292 oHint uHint (292+k)) 160 16 := by
  exact threshold_segment 292 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 292 oHint uHint (292+k)) 176 16 := by
  exact threshold_segment 292 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 292 oHint uHint (292+k)) 192 16 := by
  exact threshold_segment 292 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 292 oHint uHint (292+k)) 208 16 := by
  exact threshold_segment 292 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 292 oHint uHint (292+k)) 224 16 := by
  exact threshold_segment 292 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 292 oHint uHint (292+k)) 240 16 := by
  exact threshold_segment 292 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 292 oHint uHint (292+k)) 256 16 := by
  exact threshold_segment 292 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 292 oHint uHint (292+k)) 272 16 := by
  exact threshold_segment 292 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 292 oHint uHint (292+k)) 288 16 := by
  exact threshold_segment 292 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 292 oHint uHint (292+k)) 304 16 := by
  exact threshold_segment 292 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 292 oHint uHint (292+k)) 320 16 := by
  exact threshold_segment 292 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 292 oHint uHint (292+k)) 336 16 := by
  exact threshold_segment 292 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 292 oHint uHint (292+k)) 352 16 := by
  exact threshold_segment 292 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 292 oHint uHint (292+k)) 368 16 := by
  exact threshold_segment 292 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 292 oHint uHint (292+k)) 384 16 := by
  exact threshold_segment 292 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 292 oHint uHint (292+k)) 400 16 := by
  exact threshold_segment 292 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 292 oHint uHint (292+k)) 416 16 := by
  exact threshold_segment 292 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 292 oHint uHint (292+k)) 432 16 := by
  exact threshold_segment 292 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 292 oHint uHint (292+k)) 448 16 := by
  exact threshold_segment 292 oHint uHint 448 16 (by decide) (by decide) (by decide +kernel)


private theorem pass464 :
    segment (fun k => checkPair 292 oHint uHint (292+k)) 464 16 := by
  exact threshold_segment 292 oHint uHint 464 16 (by decide) (by decide) (by decide +kernel)


private theorem pass480 :
    segment (fun k => checkPair 292 oHint uHint (292+k)) 480 11 := by
  exact threshold_segment 292 oHint uHint 480 11 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 292 293 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224)))) (append_segment (append_segment (append_segment (append_segment pass240 pass256) (append_segment pass272 pass288)) (append_segment (append_segment pass304 pass320) (append_segment pass336 pass352))) (append_segment (append_segment (append_segment pass368 pass384) (append_segment pass400 pass416)) (append_segment (append_segment pass432 pass448) (append_segment pass464 pass480)))))

end Row292

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
