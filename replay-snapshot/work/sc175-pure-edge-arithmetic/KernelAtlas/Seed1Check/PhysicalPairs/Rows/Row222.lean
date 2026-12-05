import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row222

private def oHint (j : Nat) : Nat := (if j < 485 then (if j < 477 then (if j < 399 then (if j < 285 then (if j = 284 then 0x5ceb5932206abff4c8c461dc7576ffbe164 else 0) else (if j < 398 then (if j = 285 then 0x5d7038d22f627ff4251a5b5e7486e9cf16e else 0) else (if j = 398 then 0x495635a4d6a278483dab40da2ffe88455bb else 0))) else (if j < 401 then (if j < 400 then (if j = 399 then 0x47169604ed957978958a3c1a5ffe9d461b3 else 0) else (if j = 400 then 0x47554648e7933a28f967381aaffebc41daf else 0)) else (if j < 402 then (if j = 401 then 0x4a14b65cfd86fc48c567341afffeaa42dc7 else 0) else (if j = 402 then 0x48d5556cd5a33818b99d411a4ffe9f41daf else 0)))) else (if j < 481 then (if j < 479 then (if j < 478 then (if j = 477 then 0x4dd405fcd9963af7f1af381b6ffe7b435de else 0) else (if j = 478 then 0x4a14660cca9bb93869a13b1b5ffe9b41dba else 0)) else (if j < 480 then (if j = 479 then 0x4f13e544da9efa7845ab3d9acffe80409da else 0) else (if j = 480 then 0x4e1375f0d6983b28b57b369b1ffea33e5d5 else 0))) else (if j < 483 then (if j < 482 then (if j = 481 then 0x4d53c588b5a738a805cb41db5ffe7841dc2 else 0) else (if j = 482 then 0x52518600a69c7b1831b6375c7ffe873c9df else 0)) else (if j < 484 then (if j = 483 then 0x4d12f614d6913b28a990375beffea13edc5 else 0) else (if j = 484 then 0x5391a5c0ca957c5815b035dc6ffe7c3cdf0 else 0))))) else (if j < 627 then (if j < 621 then (if j < 619 then (if j < 486 then (if j = 485 then 0x5052353caea8396889b33edb9ffe933b1ca else 0) else (if j = 486 then 0x53522548b9a2ba67cdda3fdc0ffe603f1e3 else 0)) else (if j < 620 then (if j = 619 then 0x8a31665f5abbc3a9498f457170077dc2d50 else 0) else (if j = 620 then 0x9130952b60bd444a019441b1800790b7d77 else 0))) else (if j < 624 then (if j < 622 then (if j = 621 then 0x93b0555b72b3474969943df1700799b2593 else 0) else (if j = 622 then 0x9170b49741bd477ac96d46b0c00797b696c else 0)) else (if j < 626 then (if j = 624 then 0x9371448b43c1c41ac59441b230079db3171 else 0) else (if j = 626 then 0x9430849361b3861a899e3df07007adb0197 else 0)))) else (if j < 639 then (if j < 636 then (if j < 629 then (if j = 627 then 0x9cf063a352ba47eae1933c722007b8a21b0 else 0) else (if j = 629 then 0x96f1335724c1868bfd8543f13007b6ab97d else 0)) else (if j < 638 then (if j = 636 then 0x295ca50fa1e3883b9437007a3fc0e5a38f8 else 0) else (if j = 638 then 0x331d75afa4d10e3b68010e77deb5109f50e else 0))) else (if j < 645 then (if j < 641 then (if j = 639 then 0x291d4487cade0c6b700b007a2f84f1a54f6 else 0) else (if j = 641 then 0x2adc348f8beb465b8c6d0078cfb4e6a5509 else 0)) else (if j < 710 then (if j = 645 then 0x2a9cb5a7a7e3c6bb9824007a6f94eca2cfa else 0) else (if j = 710 then 0x2c9c82db62e8c37b394900781fecd1a2d25 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 389 then (if j < 361 then (if j < 272 then (if j < 264 then (if j = 238 then 0x803ff9fda2ace433f1f38fe74937514b47b else 0) else (if j < 265 then (if j = 264 then 0x80001e8e6541a214a9a65f34545a7394564 else 0) else (if j = 265 then 0x803ff4c184afb7b7dd1d9365d98b4049488 else 0))) else (if j < 273 then (if j = 272 then 0x8008b59a2597801d06d28323a721d47a632 else 0) else (if j < 356 then (if j = 273 then 0x801065ce3b92801d0ac27ea30719e87de2e else 0) else (if j = 356 then 0x80387db1c96756f65a29ffd9c689b985cf4 else 0)))) else (if j < 369 then (if j < 364 then (if j = 361 then 0x800019d26491d145ce5c8fa1e8e9885d26e else 0) else (if j < 365 then (if j = 364 then 0x800019b62d9e5514ba718c2308e5825d672 else 0) else (if j = 365 then 0x800018ca7592d5c5126f8fe318b1805ee6a else 0))) else (if j < 377 then (if j < 370 then (if j = 369 then 0x800019762c8d95f586848ca2e89d915ea6f else 0) else (if j = 370 then 0x80001995e19dd824be9588e3c8a98c5e275 else 0)) else (if j < 379 then (if j = 377 then 0x800019563393d9648a728ca3a8b17d6026c else 0) else (if j = 379 then 0x800019094a7ed3ab0681aadd58999d811b5 else 0))))) else (if j < 493 then (if j < 394 then (if j < 390 then (if j = 389 then 0x800018a13b7c521baaa5a99cd88197859bb else 0) else (if j < 392 then (if j = 390 then 0x800018955661d97c9a46a95b489dac891ac else 0) else (if j = 392 then 0x80001785637f97eb1a7ea35be895a7895c0 else 0))) else (if j < 487 then (if j < 396 then (if j = 394 then 0x800018f91f70581c624dab5b88e597851b2 else 0) else (if j = 396 then 0x800018218278167bd63ea9dba8a1ab86dad else 0)) else (if j < 488 then (if j = 487 then 0x8000185d4d9be68785e14ed956eb0c9c1fc else 0) else (if j = 488 then 0x80001845a088a65759ed55d986bb0a9c9ea else 0)))) else (if j < 766 then (if j < 527 then (if j = 493 then 0x800017998a77a748721d519b568f089e5e5 else 0) else (if j < 676 then (if j = 527 then 0x800016a5dd652409764c549ff6fe2b95a72 else 0) else (if j = 676 then 0x80001672107f964a5a4d8615e70210a7622 else 0))) else (if j < 778 then (if j < 767 then (if j = 766 then 0x8000185d7e5364673f0d7eed167e8d6157e else 0) else (if j = 767 then 0x800017dd855f27369af37fec868a935d987 else 0)) else (if j < 780 then (if j = 778 then 0x800018256a4fe69647587cae36669c5b584 else 0) else (if j = 780 then 0x80001785606668f5d3287b6d6672a258597 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 222 oHint uHint (222+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 222 oHint uHint (222+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 222 oHint uHint (222+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 222 oHint uHint (222+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 222 oHint uHint (222+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 222 oHint uHint (222+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 222 oHint uHint (222+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 222 oHint uHint (222+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 222 oHint uHint (222+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 222 oHint uHint (222+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 222 oHint uHint (222+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 222 oHint uHint (222+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 222 oHint uHint (222+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 222 oHint uHint (222+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 222 oHint uHint (222+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 222 oHint uHint (222+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 222 oHint uHint (222+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 222 oHint uHint (222+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 222 oHint uHint (222+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 222 oHint uHint (222+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 222 oHint uHint (222+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 222 oHint uHint (222+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 222 oHint uHint (222+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 222 oHint uHint (222+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 222 oHint uHint (222+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 222 oHint uHint (222+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 222 oHint uHint (222+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 222 oHint uHint (222+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 222 oHint uHint (222+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 222 oHint uHint (222+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 222 oHint uHint (222+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 222 oHint uHint (222+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 222 oHint uHint (222+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 222 oHint uHint (222+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 222 oHint uHint (222+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 222 oHint uHint (222+k)) 560 1 := by
  decide +kernel


theorem checked : Rows 222 223 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272))))) (append_segment (append_segment (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416)))) (append_segment (append_segment (append_segment pass432 pass448) (append_segment pass464 pass480)) (append_segment (append_segment pass496 pass512) (append_segment pass528 (append_segment pass544 pass560))))))

end Row222

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
