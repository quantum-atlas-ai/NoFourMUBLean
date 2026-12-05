import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row149

private def oHint (j : Nat) : Nat := (if j < 452 then (if j < 359 then (if j < 193 then (if j < 191 then (if j < 190 then (if j = 189 then 0xa62f3acdb21691cffe36ddde080d33a60f3 else 0) else (if j = 190 then 0xa8f11b65af25cd1ffe20e59d97c532b10c2 else 0)) else (if j < 192 then (if j = 191 then 0xa270ea4d752013effe4bdc5fc7d526ae8d6 else 0) else (if j = 192 then 0xa4affabdb61f90affe22e15f57ed27a90d7 else 0))) else (if j < 356 then (if j < 194 then (if j = 193 then 0xa4f29aa192288f9ffe3ce49fa7c522b34ad else 0) else (if j = 194 then 0x9ff1fb51c517101ffe1be39e77a50db34e1 else 0)) else (if j < 357 then (if j = 356 then 0x36d94743922da86965024ced52ea31ffd00 else 0) else (if j < 358 then (if j = 357 then 0x31d5a687a63262f8c5884b6cf1e63effd3d else 0) else (if j = 358 then 0x3597463fa62c67aad0e64cee62c629ffd02 else 0))))) else (if j < 441 then (if j < 373 then (if j < 372 then (if j = 359 then 0x3957e72f842aa3b9118351ab82f62dffd09 else 0) else (if j = 372 then 0x37d7c7c78f262787798b4d2c82a644ffd06 else 0)) else (if j < 374 then (if j = 373 then 0x36d596fba22f2197ddcc4deae1f64dffd3e else 0) else (if j < 375 then (if j = 374 then 0x351456c3b12268287d6d49ad224654ffd14 else 0) else (if j = 375 then 0x33937727b21e6957918a426c41ea6fffd38 else 0)))) else (if j < 449 then (if j < 442 then (if j = 441 then 0x385667137e2a60d8f5c44eaa12a635ffd36 else 0) else (if j = 442 then 0x3413b637a3361aa88a244feae18e38ffd63 else 0)) else (if j < 450 then (if j = 449 then 0x370fa6cbe11da69751af40e9012aa1ffd6e else 0) else (if j < 451 then (if j = 450 then 0x35d266e3a11f637839dd4669f1fa5dffd5b else 0) else (if j = 451 then 0x3892468fbc2aa027fded4c69318e65ffd61 else 0)))))) else (if j < 753 then (if j < 741 then (if j < 454 then (if j < 453 then (if j = 452 then 0x3914e79f951be747c1a946a9f26a67ffd34 else 0) else (if j = 453 then 0x3892d747c320a626e5c748eaf1c67affd2e else 0)) else (if j < 455 then (if j = 454 then 0x330e066fea1aa67719d93eaae0e699ffd71 else 0) else (if j = 455 then 0x384c362bf3192447d5d94127d0d6a5ffd92 else 0))) else (if j < 743 then (if j < 742 then (if j = 741 then 0xf4a16349c4fffc84fc6d86444f0fb6279aa else 0) else (if j = 742 then 0xf36174098efffa75507e8d039e33bd265ce else 0)) else (if j < 744 then (if j = 743 then 0xfba4735de8fe3ff52c078101ffd3c81f5c4 else 0) else (if j < 752 then (if j = 744 then 0xf122d4499bfff9d47ca08505ce73b835d7f else 0) else (if j = 752 then 0xf4e0d2f1eafe3cb6800191009e83b11ea0a else 0))))) else (if j < 758 then (if j < 755 then (if j < 754 then (if j = 753 then 0xde6143e623def9277c018985fd7f572fa21 else 0) else (if j = 754 then 0xe3a062d234eaf897b80197c20d974e2ea33 else 0)) else (if j < 756 then (if j = 755 then 0xf0a1f381e9f27b86b81296401e3b831e63c else 0) else (if j < 757 then (if j = 756 then 0xe26073b60def3657b8019f010cc75037632 else 0) else (if j = 757 then 0xf7a3626e1cfc3e75c40c8e401fa3921f5f2 else 0)))) else (if j < 760 then (if j < 759 then (if j = 758 then 0xf6229371abfffb2478b18f02ef279d271b3 else 0) else (if j = 759 then 0xf5a4734debfcbb85903d91801edb9e265ec else 0)) else (if j < 761 then (if j = 760 then 0xd0e014a22ccfb438c80193868bf3213ce53 else 0) else (if j < 762 then (if j = 761 then 0xd1e1f45649d075d82c018d872cbf153ee30 else 0) else (if j = 762 then 0xd120944a4fca333930019744ac37043f265 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 388 then (if j < 282 then (if j < 241 then (if j < 163 then (if j < 158 then (if j = 157 then 0x80001aed7597da27061ab19aaa4992709ba else 0) else (if j < 162 then (if j = 158 then 0x80001a89669f9ba7a9e0afda5a7d986e5bc else 0) else (if j = 162 then 0x80001ac590a05a36a1ffb05a7a71936e1c5 else 0))) else (if j < 220 then (if j = 163 then 0x80001b253ca01c06762caf5a3a9996705b9 else 0) else (if j < 238 then (if j = 220 then 0x80359787ff6c5c15355e74b936f95995535 else 0) else (if j = 238 then 0x803ff6ca56e25ee03a7487a3526dbdd71fc else 0)))) else (if j < 277 then (if j < 251 then (if j = 241 then 0x803ff525dccaa492d6b18862f299afcd620 else 0) else (if j < 265 then (if j = 251 then 0x803ff0a7efbb1c6641aa9e505cfd4f492d7 else 0) else (if j = 265 then 0x803ff4bddede26430e5491603291a0c8256 else 0))) else (if j < 279 then (if j = 277 then 0x800019ae8d994dc7bdd19da7a946405d110 else 0) else (if j < 280 then (if j = 279 then 0x800019ea6e9a9d94ed979ee7d8f2305b92d else 0) else (if j = 280 then 0x8000193a7ea0145765919c2769623e59522 else 0))))) else (if j < 309 then (if j < 285 then (if j < 283 then (if j = 282 then 0x80001a7e62945f13b1cea1a83896265f92c else 0) else (if j < 284 then (if j = 283 then 0x80001a8e8d8f1ce4a999a1e918ce2e5a91f else 0) else (if j = 284 then 0x80001a4e7198a5f3f540a168089a2a59943 else 0))) else (if j < 291 then (if j = 285 then 0x80001b267d9a2a221d2ca628f8362059543 else 0) else (if j < 307 then (if j = 291 then 0x80001ab66d91e0f46974a46828b6285a52e else 0) else (if j = 307 then 0x800d54edfca1ce5ffd5e859a18ca265d287 else 0)))) else (if j < 312 then (if j < 310 then (if j = 309 then 0x800018e68e931487eda59a27d936435ad24 else 0) else (if j < 311 then (if j = 310 then 0x800019f29e90dfa5d5329ee8f8f2355692d else 0) else (if j = 311 then 0x800019ceab9496a948d28c2779b66c60901 else 0))) else (if j < 384 then (if j = 312 then 0x800019d2819a1ff5d52d9ce7c90e3858536 else 0) else (if j < 385 then (if j = 384 then 0x80001a3d7a4ce817da46a19636924c7b644 else 0) else (if j = 385 then 0x80001a3d9a5165277e59a3d6367e347f249 else 0)))))) else (if j < 666 then (if j < 594 then (if j < 467 then (if j < 397 then (if j = 388 then 0x800019f16d52e648c2349fd6c6ae487da35 else 0) else (if j < 420 then (if j = 397 then 0x803ffbcdb95fa045ea59cfa147edeb65139 else 0) else (if j = 420 then 0x803ff9c156898e178f63a1df23c4bdb9ae7 else 0))) else (if j < 589 then (if j = 467 then 0x800019d17f56e387e67ba3164676257fa58 else 0) else (if j < 592 then (if j = 589 then 0x8000142a1ca5a45d2cb36621b885efc3d30 else 0) else (if j = 592 then 0x800012f60eaea45fd0415d20a845fbd4926 else 0)))) else (if j < 663 then (if j < 660 then (if j = 594 then 0x8000133a289c688e148c63a0d82dfdcc92e else 0) else (if j < 662 then (if j = 660 then 0x8000182687821e25de0f7f25c9095278a33 else 0) else (if j = 662 then 0x800018b24da65385de3c766479695381e29 else 0))) else (if j < 664 then (if j = 663 then 0x8000179645a793361a7f71a419756282e2c else 0) else (if j < 665 then (if j = 664 then 0x800018966a925975b2237ca5192d507c232 else 0) else (if j = 665 then 0x800018de75a016c5b9f779a559554881222 else 0))))) else (if j < 763 then (if j < 669 then (if j < 667 then (if j = 666 then 0x800018967fa35315b2307625994d4e8022c else 0) else (if j < 668 then (if j = 667 then 0x800018fea392596501fd7ca64909417ca35 else 0) else (if j = 668 then 0x800017da8695dac5c2107825c939507fa28 else 0))) else (if j < 710 then (if j = 669 then 0x8000178a54a816951a7a7424096d5183236 else 0) else (if j < 711 then (if j = 710 then 0x803ff681bbdf1a454e378c950d118b4f27d else 0) else (if j = 711 then 0x80001b416d4e27969e63aa9ad5f6525f26b else 0)))) else (if j < 769 then (if j < 764 then (if j = 763 then 0x80001d91d91aa8a6622eab5976325964657 else 0) else (if j < 765 then (if j = 764 then 0x80067e4e1d006796563ba45aa692466a644 else 0) else (if j = 765 then 0x8009ae6a2f0068564a199e5a96da4370634 else 0))) else (if j < 772 then (if j = 769 then 0x80001cf9a12aa6764a78ac5ad5fa525ee6a else 0) else (if j < 775 then (if j = 772 then 0x80001bf9d02ca6670a50a7d9b64e5063e63 else 0) else (if j = 775 then 0x80001b99ba44a7060256a6daf6025363664 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 149 oHint uHint (149+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 149 oHint uHint (149+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 149 oHint uHint (149+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 149 oHint uHint (149+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 149 oHint uHint (149+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 149 oHint uHint (149+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 149 oHint uHint (149+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 149 oHint uHint (149+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 149 oHint uHint (149+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 149 oHint uHint (149+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 149 oHint uHint (149+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 149 oHint uHint (149+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 149 oHint uHint (149+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 149 oHint uHint (149+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 149 oHint uHint (149+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 149 oHint uHint (149+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 149 oHint uHint (149+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 149 oHint uHint (149+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 149 oHint uHint (149+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 149 oHint uHint (149+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 149 oHint uHint (149+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 149 oHint uHint (149+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 149 oHint uHint (149+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 149 oHint uHint (149+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 149 oHint uHint (149+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 149 oHint uHint (149+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 149 oHint uHint (149+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 149 oHint uHint (149+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 149 oHint uHint (149+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 149 oHint uHint (149+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 149 oHint uHint (149+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 149 oHint uHint (149+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 149 oHint uHint (149+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 149 oHint uHint (149+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 149 oHint uHint (149+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 149 oHint uHint (149+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 149 oHint uHint (149+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 149 oHint uHint (149+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 149 oHint uHint (149+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 149 oHint uHint (149+k)) 624 10 := by
  decide +kernel


theorem checked : Rows 149 150 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304))))) (append_segment (append_segment (append_segment (append_segment pass320 pass336) (append_segment pass352 (append_segment pass368 pass384))) (append_segment (append_segment pass400 pass416) (append_segment pass432 (append_segment pass448 pass464)))) (append_segment (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))) (append_segment (append_segment pass560 pass576) (append_segment pass592 (append_segment pass608 pass624))))))

end Row149

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
