import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row446

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 555 then (if j < 512 then (if j < 482 then (if j < 479 then (if j < 478 then (if j = 477 then 0x8000185e1366e358d1d39656e7523683225 else 0) else (if j = 478 then 0x800016fa236ca827f1ef9054d7ea4883225 else 0)) else (if j < 480 then (if j = 479 then 0x800016fe0875a48925d491d4a7b24188e21 else 0) else (if j < 481 then (if j = 480 then 0x800016aa0f70a928e9bb8d14b7fe528621b else 0) else (if j = 481 then 0x800016d9e17e654832118f93f7aa558622c else 0)))) else (if j < 485 then (if j < 483 then (if j = 482 then 0x80001745cb6fe6f8c2088bd5179e5385e30 else 0) else (if j < 484 then (if j = 483 then 0x8000171a3f5568f8b1ee8e1627f62e84e2b else 0) else (if j = 484 then 0x800017f60060243955ef9056b76a3186e2f else 0))) else (if j < 486 then (if j = 485 then 0x80001559d580e938ae168792681a6389e2c else 0) else (if j < 511 then (if j = 486 then 0x80001789d574a2190a178f95a7524387634 else 0) else (if j = 511 then 0x8000163679944f6fc0bf7d6529554ba45a0 else 0))))) else (if j < 538 then (if j < 528 then (if j < 520 then (if j = 512 then 0x80038622728c8f8ffcd881a4d911499f5b8 else 0) else (if j < 521 then (if j = 520 then 0x8000179ee888d56ad10a7d68a9613d9dd7f else 0) else (if j = 521 then 0x800017be958cd85a9d207f6729553ea0d85 else 0))) else (if j < 529 then (if j = 528 then 0x8000197a6779d7a9b1727f6848b15d9819a else 0) else (if j < 533 then (if j = 529 then 0x800018ce5c8a1a899d3c81a729014a9a59b else 0) else (if j = 533 then 0x8000156e6066e309fdfb77d928a1c39e236 else 0)))) else (if j < 542 then (if j < 539 then (if j = 538 then 0x800018d9d155e469360d91d4269a499d615 else 0) else (if j < 541 then (if j = 539 then 0x800018c5bf692508b5ed9395666a469b611 else 0) else (if j = 541 then 0x800018818d5ea569562b8f1566ba309da1e else 0))) else (if j < 543 then (if j = 542 then 0x80001815ea65a738c9d392152646619ae0b else 0) else (if j < 554 then (if j = 543 then 0x80001741fa586469ee1379d5f861e6a4636 else 0) else (if j = 554 then 0x800018ba3a526379adab9553562a6ca1200 else 0)))))) else (if j < 589 then (if j < 560 then (if j < 557 then (if j < 556 then (if j = 555 then 0x800018666b62e369296f969435e27b9edf9 else 0) else (if j = 556 then 0x80001839eb516739bddd90d45656649ee07 else 0)) else (if j < 558 then (if j = 557 then 0x8000180a145ca2e95df08f94867e509ea15 else 0) else (if j < 559 then (if j = 558 then 0x800017be346aa5f8d59d92d5360a719c202 else 0) else (if j = 559 then 0x8000174e075ee63991e08dd5365a5c9e610 else 0)))) else (if j < 585 then (if j < 561 then (if j = 560 then 0x800017fe5951659a01879253f5ee81a19fb else 0) else (if j < 575 then (if j = 561 then 0x80001869fa5a6479b5cc9254864656a1207 else 0) else (if j = 575 then 0x803ff7218a8e53ec9a11c10f882ea251a17 else 0))) else (if j < 586 then (if j = 585 then 0x8008e542689a0f1ffcec7e63c8e9849d9af else 0) else (if j < 588 then (if j = 586 then 0x8009760e65960f0ffccc81a378cd719cdc2 else 0) else (if j = 588 then 0x800bb6125b900ddffcff8463489d6f995d4 else 0))))) else (if j < 602 then (if j < 592 then (if j < 590 then (if j = 589 then 0x800015a665a58d2ff4c77864c97169a7989 else 0) else (if j < 591 then (if j = 590 then 0x8000165a4d9f127f589f7da3e94158a69a1 else 0) else (if j = 591 then 0x8000166e5f9491eff493822449253ba51b3 else 0))) else (if j < 593 then (if j = 592 then 0x8000e5764fa40f1ffccd7925c93565a2d9a else 0) else (if j < 599 then (if j = 593 then 0x800a765241994ccffcf57fe468b573985ce else 0) else (if j = 599 then 0x80001a32658313a9dd567e2848c54e9c993 else 0)))) else (if j < 671 then (if j < 658 then (if j = 602 then 0x800019fa64811419458c7e2818b56398197 else 0) else (if j < 670 then (if j = 658 then 0x803e05353f9588cffe8fabd597dabf4a626 else 0) else (if j = 670 then 0x803ff45a1daa1e73c74bc516b96e1c998a5 else 0))) else (if j < 766 then (if j = 671 then 0x803ff2b1f79f25a54b34c95519a1f7a34a4 else 0) else (if j < 778 then (if j = 766 then 0x8036be65b66bd616161cffdb47b9746894b else 0) else (if j = 778 then 0x8036fe7da66c58449e5fffda67d96f6c948 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 446 oHint uHint (446+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 446 oHint uHint (446+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 446 oHint uHint (446+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 446 oHint uHint (446+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 446 oHint uHint (446+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 446 oHint uHint (446+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 446 oHint uHint (446+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 446 oHint uHint (446+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 446 oHint uHint (446+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 446 oHint uHint (446+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 446 oHint uHint (446+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 446 oHint uHint (446+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 446 oHint uHint (446+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 446 oHint uHint (446+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 446 oHint uHint (446+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 446 oHint uHint (446+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 446 oHint uHint (446+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 446 oHint uHint (446+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 446 oHint uHint (446+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 446 oHint uHint (446+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 446 oHint uHint (446+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 446 oHint uHint (446+k)) 336 1 := by
  decide +kernel


theorem checked : Rows 446 447 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336)))))

end Row446

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
