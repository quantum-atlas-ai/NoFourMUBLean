import KernelAtlas.Seed1Check.PhysicalPairs.CachedBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row318

private def oHint (j : Nat) : Nat := (if j < 450 then (if j < 359 then (if j < 355 then (if j < 353 then (if j < 352 then (if j = 351 then 0xb8e51ac183804c7f0949a0983810d4ffd30 else 0) else (if j = 352 then 0xae23593dab88502ffce79718185919dd588 else 0)) else (if j < 354 then (if j = 353 then 0xba26fa69857c10bffceba75777f8c6f515f else 0) else (if j = 354 then 0xb66589f59b81917ffcd0a2174838dcef168 else 0))) else (if j < 357 then (if j < 356 then (if j = 355 then 0xb325c9bd9d7f575ffc85a3171828f4db99c else 0) else (if j = 356 then 0xb8670a39917c138ffcbdae169800dbe417b else 0)) else (if j < 358 then (if j = 357 then 0xb666ea21977b964ffc91aad5582d06da18b else 0) else (if j = 358 then 0xb7270a199e7a12effcc9a6559850e8e8d76 else 0)))) else (if j < 375 then (if j < 373 then (if j < 372 then (if j = 359 then 0xbc294a696e76d5cffcc5ae5787f0b1fa540 else 0) else (if j = 372 then 0xbba99a757275549ffcd7b996a7d0c6e6d62 else 0)) else (if j < 374 then (if j = 373 then 0xbb29ba896b75d79ffca6b7d6b7b0ede494d else 0) else (if j = 374 then 0xba29aa5d8173d42ffcdab055a824d4ed957 else 0))) else (if j < 442 then (if j < 441 then (if j = 375 then 0xb968ea5d8576d42ffccab994a808fad8d73 else 0) else (if j = 441 then 0xbb289a6d797916affca1b05677f4d8ef54a else 0)) else (if j < 449 then (if j = 442 then 0xbca95ac17976579ffc87ae1567f503f1d2a else 0) else (if j = 449 then 0xbb2beaad5471174ffcccc8d617791ed7123 else 0))))) else (if j < 648 then (if j < 454 then (if j < 452 then (if j < 451 then (if j = 450 then 0xbba96a957a76956ffcb3b794b804fde5d44 else 0) else (if j = 451 then 0xbdec0af14f70581ffcb6bed6b784ffeecfe else 0)) else (if j < 453 then (if j = 452 then 0xbc2a3a856675156ffcd2c255f7c0dfdf551 else 0) else (if j = 453 then 0xba6bea695a7016affce5c1d657c0e7dd949 else 0))) else (if j < 579 then (if j < 455 then (if j = 454 then 0xbb6aeaa57173553ffcc9bed3e7fd1fdc13a else 0) else (if j = 455 then 0xbdad5b214e6d165ffcd3c755678534e90d1 else 0)) else (if j < 583 then (if j = 579 then 0x37d6318f259cc5cae2e3007caa60c4da185 else 0) else (if j = 583 then 0x3bd652271ba700cbeea90079ba84ecd399e else 0)))) else (if j < 656 then (if j < 654 then (if j < 649 then (if j = 648 then 0x3b54f12b239ec51b4ee5007b9a78acda1a9 else 0) else (if j = 649 then 0x4453f28ef29a801b531f12b979b0f8bd5d7 else 0)) else (if j < 655 then (if j = 654 then 0x401301bb04a7801bfae205baca08eccb9b6 else 0) else (if j = 655 then 0x50570356c4a2801c0acd233319a144b65cd else 0))) else (if j < 747 then (if j < 657 then (if j = 656 then 0x44d6412ef1b4c01d4e8b0935da990ad119f else 0) else (if j = 657 then 0x5216b33ebcad401cd27c20b1a9d952b6dd2 else 0)) else (if j < 748 then (if j = 747 then 0x7d29ec7e28249f8981d1482ca8c0d8ffd1c else 0) else (if j = 748 then 0x7aa94ae69d2a6099759e46ed08a107ffcf1 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 447 then (if j < 409 then (if j < 404 then (if j = 403 then 0x80074836365031f7ed637366d655ffffc3f else 0) else (if j = 404 then 0x800658e6595430d7892f76a7e60a13ffc1e else 0)) else (if j < 410 then (if j = 409 then 0x800588fa37506f48095376a7163dfeffc33 else 0) else (if j < 440 then (if j = 410 then 0x800389ae6752eed79d0e7c6825ce14ffc10 else 0) else (if j = 440 then 0x802ee4896ba6975a62cd5e27872eb3e4c01 else 0)))) else (if j < 506 then (if j < 459 then (if j = 447 then 0x80388747ff5499a5120756fe9651d1c105c else 0) else (if j = 459 then 0x8000178267616cc4924b636a559343a18a2 else 0)) else (if j < 537 then (if j = 506 then 0x803646cfff601a63e6365cfc2651f2c882c else 0) else (if j < 554 then (if j = 537 then 0x803ff7fc9af8a6e571b75bdf9ddf2c74426 else 0) else (if j = 554 then 0x803ff5c116f82a16715a639eedbf5c62039 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 318 oHint uHint (318+k)) 0 16 := by
  exact cached_segment 318 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 318 oHint uHint (318+k)) 16 16 := by
  exact cached_segment 318 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 318 oHint uHint (318+k)) 32 16 := by
  exact cached_segment 318 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 318 oHint uHint (318+k)) 48 16 := by
  exact cached_segment 318 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 318 oHint uHint (318+k)) 64 16 := by
  exact cached_segment 318 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 318 oHint uHint (318+k)) 80 16 := by
  exact cached_segment 318 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 318 oHint uHint (318+k)) 96 16 := by
  exact cached_segment 318 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 318 oHint uHint (318+k)) 112 16 := by
  exact cached_segment 318 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 318 oHint uHint (318+k)) 128 16 := by
  exact cached_segment 318 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 318 oHint uHint (318+k)) 144 16 := by
  exact cached_segment 318 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 318 oHint uHint (318+k)) 160 16 := by
  exact cached_segment 318 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 318 oHint uHint (318+k)) 176 16 := by
  exact cached_segment 318 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 318 oHint uHint (318+k)) 192 16 := by
  exact cached_segment 318 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 318 oHint uHint (318+k)) 208 16 := by
  exact cached_segment 318 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 318 oHint uHint (318+k)) 224 16 := by
  exact cached_segment 318 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 318 oHint uHint (318+k)) 240 16 := by
  exact cached_segment 318 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 318 oHint uHint (318+k)) 256 16 := by
  exact cached_segment 318 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 318 oHint uHint (318+k)) 272 16 := by
  exact cached_segment 318 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 318 oHint uHint (318+k)) 288 16 := by
  exact cached_segment 318 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 318 oHint uHint (318+k)) 304 16 := by
  exact cached_segment 318 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 318 oHint uHint (318+k)) 320 16 := by
  exact cached_segment 318 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 318 oHint uHint (318+k)) 336 16 := by
  exact cached_segment 318 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 318 oHint uHint (318+k)) 352 16 := by
  exact cached_segment 318 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 318 oHint uHint (318+k)) 368 16 := by
  exact cached_segment 318 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 318 oHint uHint (318+k)) 384 16 := by
  exact cached_segment 318 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 318 oHint uHint (318+k)) 400 16 := by
  exact cached_segment 318 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 318 oHint uHint (318+k)) 416 16 := by
  exact cached_segment 318 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 318 oHint uHint (318+k)) 432 16 := by
  exact cached_segment 318 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 318 oHint uHint (318+k)) 448 16 := by
  exact cached_segment 318 oHint uHint 448 16 (by decide) (by decide) (by decide +kernel)


private theorem pass464 :
    segment (fun k => checkPair 318 oHint uHint (318+k)) 464 1 := by
  exact cached_segment 318 oHint uHint 464 1 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 318 319 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224)))) (append_segment (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336))) (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 pass400)) (append_segment (append_segment pass416 pass432) (append_segment pass448 pass464)))))

end Row318

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
