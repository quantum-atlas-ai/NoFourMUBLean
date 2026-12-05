import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row355

private def oHint (j : Nat) : Nat := (if j < 585 then (if j < 419 then (if j < 416 then (if j < 404 then (if j = 403 then 0xc8d6526ec13dfff87982393676f68965ddc else 0) else (if j < 407 then (if j = 404 then 0xc9d6e29eb443bff8318035f756fe765e20c else 0) else (if j = 407 then 0xca576286d245bff81d6438b6968ac6655bc else 0))) else (if j < 417 then (if j = 416 then 0x32a78af5446e91ff9143c0d687cd53ffc50 else 0) else (if j < 418 then (if j = 417 then 0x3aa64add6976100f1543b25667e57bffc5d else 0) else (if j = 418 then 0x44a41ab9687ccf1d31bca41818197effc6e else 0)))) else (if j < 513 then (if j < 511 then (if j = 419 then 0x4024faa9517b12ce3d5eaad8f7c972ffc62 else 0) else (if j < 512 then (if j = 511 then 0x8b71f276e7b7c57a72a20074bb794bed0d9 else 0) else (if j = 512 then 0x99b252eae4a78198ef6700793aad1feb4f9 else 0))) else (if j < 518 then (if j = 513 then 0x77b261f2cec48fea91fc0070dc8d76f0c95 else 0) else (if j < 584 then (if j = 518 then 0x8e32c24afbaf8a39e6900076db5d12e790c else 0) else (if j = 584 then 0x886bc46659b4401a4b2225ae4a29e4da8b2 else 0))))) else (if j < 591 then (if j < 588 then (if j < 586 then (if j = 585 then 0x7d31e142a7ce850bf67900716c11b2f8853 else 0) else (if j < 587 then (if j = 586 then 0x8df0a336b3b8001a230d03b42b157cf30a7 else 0) else (if j = 587 then 0x8eeae62228a241d68bff26700991ede348c else 0))) else (if j < 589 then (if j = 588 then 0x9a7083f2a6a4801813bd07773a594aedcdd else 0) else (if j < 590 then (if j = 589 then 0x7432d0f2b7d3d13c997e006f0cf191e7ca2 else 0) else (if j = 590 then 0x7ff201f6c2c88dab91d70071cc1d60ea8d3 else 0)))) else (if j < 594 then (if j < 592 then (if j = 591 then 0x92f242a6e5af0659eace00769b211cea10c else 0) else (if j < 593 then (if j = 592 then 0x8071729288c30b4872ef0072ebc19bfc458 else 0) else (if j = 593 then 0x9b2ec4f68e9a4545c7ff1335c9cd61e44f7 else 0))) else (if j < 597 then (if j < 596 then (if j = 594 then 0x7ab1e18aafbfcf89c67f0072ac1d75fe061 else 0) else (if j = 596 then 0x7c3281dad7c4919ad9cb0071fc6546e94db else 0)) else (if j < 714 then (if j = 597 then 0x7df26146d3ba12a9726800746c092cf94a6 else 0) else (if j = 714 then 0x74991a5b1e11e2a9ed704faab8b9bbffc34 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 619 then (if j < 497 then (if j = 488 then 0x8036c6bfff6216f4d628573bc6de25b8028 else 0) else (if j < 507 then (if j = 497 then 0x8035b6e3ff5f1804a228597a870628bd412 else 0) else (if j = 507 then 0x802d5666e18055a7a64e6ea5a756efc8c01 else 0))) else (if j < 623 then (if j = 619 then 0x800018e666526ff4adf75f2a1675acc757d else 0) else (if j < 671 then (if j = 623 then 0x800017fa244b34354224572986a59ad8169 else 0) else (if j = 671 then 0x800018d6284c7ce68cff8d59e5875b8ad49 else 0))))

private theorem pass000 :
    segment (fun k => checkPair 355 oHint uHint (355+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 355 oHint uHint (355+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 355 oHint uHint (355+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 355 oHint uHint (355+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 355 oHint uHint (355+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 355 oHint uHint (355+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 355 oHint uHint (355+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 355 oHint uHint (355+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 355 oHint uHint (355+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 355 oHint uHint (355+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 355 oHint uHint (355+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 355 oHint uHint (355+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 355 oHint uHint (355+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 355 oHint uHint (355+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 355 oHint uHint (355+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 355 oHint uHint (355+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 355 oHint uHint (355+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 355 oHint uHint (355+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 355 oHint uHint (355+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 355 oHint uHint (355+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 355 oHint uHint (355+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 355 oHint uHint (355+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 355 oHint uHint (355+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 355 oHint uHint (355+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 355 oHint uHint (355+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 355 oHint uHint (355+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 355 oHint uHint (355+k)) 416 12 := by
  decide +kernel


theorem checked : Rows 355 356 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)))) (append_segment (append_segment (append_segment pass208 (append_segment pass224 pass240)) (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304))) (append_segment (append_segment pass320 (append_segment pass336 pass352)) (append_segment (append_segment pass368 pass384) (append_segment pass400 pass416)))))

end Row355

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
