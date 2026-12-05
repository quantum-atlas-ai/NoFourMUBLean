import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row215

private def oHint (j : Nat) : Nat := (if j < 480 then (if j < 402 then (if j < 400 then (if j < 399 then (if j = 398 then 0x4b5565c4c7abb5a835ba48de1ffe733d590 else 0) else (if j = 399 then 0x4995c62cde9e36e88998441e7ffe863d587 else 0)) else (if j < 401 then (if j = 400 then 0x4a147678d89a7808e97240dedffea438d81 else 0) else (if j = 401 then 0x4d1426a0ef8d79b8d1713e1f5ffe8f3a194 else 0))) else (if j < 478 then (if j < 477 then (if j = 402 then 0x4b945580c8acf5a899ad489e5ffe8938d87 else 0) else (if j = 477 then 0x5013a628c99eb7f801bd431f5ffe603bdaa else 0)) else (if j < 479 then (if j = 478 then 0x4c93a630baa4b6b861af44df5ffe823998a else 0) else (if j = 479 then 0x51d3556ccda7b78845ba471ecffe65389ab else 0)))) else (if j < 484 then (if j < 482 then (if j < 481 then (if j = 480 then 0x5092e624c59f78b8bd87409f2ffe8a361a3 else 0) else (if j = 481 then 0x4f9325a4a4b0b5d805d94c1f1ffe5f3ad90 else 0)) else (if j < 483 then (if j = 482 then 0x5451463491a4f8384dc344605ffe6b359a2 else 0) else (if j = 483 then 0x50125640c8997888a59d42203ffe8635d91 else 0))) else (if j < 486 then (if j < 485 then (if j = 484 then 0x565175f0bc9df92829be42e07ffe5b355b7 else 0) else (if j = 485 then 0x531175589eb1b6e87dc2491f8ffe7a32d9a else 0)) else (if j < 710 then (if j = 486 then 0x5591c568abac3747d9e84bdfdffe42385ac else 0) else (if j = 710 then 0x2b5dc2a763eb039af15f0abd3ffcb8994e2 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 378 then (if j < 358 then (if j < 286 then (if j < 267 then (if j < 265 then (if j = 238 then 0x803ffa019ea724d3aa169d272a4b104a047 else 0) else (if j < 266 then (if j = 265 then 0x803ff4457ea9ba57f52c9e65fa830448058 else 0) else (if j = 266 then 0x80001971fd50a5b80a077ae4087a2786975 else 0))) else (if j < 269 then (if j < 268 then (if j = 267 then 0x80001921c25a2727b22f7462d8d23084d8a else 0) else (if j = 268 then 0x80001859be7124c80a1a6c22c8ae4687596 else 0)) else (if j < 271 then (if j = 269 then 0x80001909d256e4e8921f72e3788e288998d else 0) else (if j = 271 then 0x800017998269a818924d682068ea4f89da9 else 0)))) else (if j < 289 then (if j < 287 then (if j = 286 then 0x8000168db28fa318d20861a168926b8adaa else 0) else (if j < 288 then (if j = 287 then 0x80001725767e64c8fe3d60e108c2598b5b6 else 0) else (if j = 288 then 0x80001719d574e4b8e2106ae1c86e558c596 else 0))) else (if j < 354 then (if j < 290 then (if j = 289 then 0x80001719c486a0694a046562a856518d9a5 else 0) else (if j = 290 then 0x80001905a16ba518d5eb6a6328d23989194 else 0)) else (if j < 356 then (if j = 354 then 0x80380bfa056858fbe0d5ffd5f7f54a8d523 else 0) else (if j = 356 then 0x80378d51cd659a76adf9ffd668354d8a11a else 0))))) else (if j < 366 then (if j < 362 then (if j < 360 then (if j = 358 then 0x80382c321165944a0989ffd4d7fd559151a else 0) else (if j < 361 then (if j = 360 then 0x800018f2cf9390d58a36a520ea84f45666f else 0) else (if j = 361 then 0x80001a527a958e553e67a2e0eabcf45227b else 0))) else (if j < 364 then (if j < 363 then (if j = 362 then 0x8000190a649dd4c5663d9ea1aa79045766c else 0) else (if j = 363 then 0x80001762af9456b64a289fa16a1d135c261 else 0)) else (if j < 365 then (if j = 364 then 0x80001a2a43a312a4027ea1622ac8e451a7d else 0) else (if j = 365 then 0x8000192e8c96d3b4627ca3a22a84e754676 else 0)))) else (if j < 370 then (if j < 368 then (if j < 367 then (if j = 366 then 0x800018e28a8d133692319f60aa391e59267 else 0) else (if j = 367 then 0x80001a165b8fd4f4ea58a0e1ba70fe56a6e else 0)) else (if j < 369 then (if j = 368 then 0x80001852769054a616669f616a391257e6d else 0) else (if j = 369 then 0x800019de3d9053d4ea96a0a20a74fb53a79 else 0))) else (if j < 376 then (if j < 371 then (if j = 370 then 0x800019f9f0a2562402a99ea30a88f25227c else 0) else (if j = 371 then 0x8000189e13a5d884de719ba2ea59065726d else 0)) else (if j < 377 then (if j = 376 then 0x800018a26792592552419e225a0d0f5b264 else 0) else (if j = 377 then 0x800019ba4897d7c3c281a0630a58ef55a75 else 0)))))) else (if j < 497 then (if j < 487 then (if j < 472 then (if j < 387 then (if j = 378 then 0x800018465592d7d5527e9c62e9e11156e7c else 0) else (if j < 471 then (if j = 387 then 0x80365711c3e953b9992d81162ffd58641b2 else 0) else (if j = 471 then 0x803696d1e2eb924929488215bffd50661b5 else 0))) else (if j < 475 then (if j < 474 then (if j = 472 then 0x803707316ee6529ae5487f970ffd6a615a3 else 0) else (if j = 474 then 0x803766c5bbea139a35228255fffd59635b2 else 0)) else (if j < 476 then (if j = 475 then 0x8036e635abe695a9fd528595bffd55651a7 else 0) else (if j = 476 then 0x803746e18ee4d389cd7684d6cffd526519c else 0)))) else (if j < 490 then (if j < 488 then (if j = 487 then 0x8000182d5d9d650779f46157c8aa7c9320e else 0) else (if j < 489 then (if j = 488 then 0x80001819ad8b24c749fe6797f8727b941fe else 0) else (if j = 489 then 0x80001925408c6677d5e75fd808667f95216 else 0))) else (if j < 495 then (if j < 493 then (if j = 490 then 0x800016d16f922648edf4605a288a7e961e7 else 0) else (if j = 493 then 0x8000177d967ba5885e2a6499b84e7695df5 else 0)) else (if j < 496 then (if j = 495 then 0x800017016f8e28b782296458b89685915f7 else 0) else (if j = 496 then 0x800016cd8c90a3e7c24c64d9089a6f92e01 else 0))))) else (if j < 687 then (if j < 676 then (if j < 499 then (if j = 497 then 0x80001759ba76a807423f69d8c84e81929f2 else 0) else (if j < 501 then (if j = 499 then 0x8000170d288aa718ea3d5dda287e7794a01 else 0) else (if j = 501 then 0x80001609777d2978f639629af86683949db else 0))) else (if j < 684 then (if j < 680 then (if j = 676 then 0x8000175dcb85554a724e8c917911a6a5a3c else 0) else (if j = 680 then 0x80001cf8d67fd7386660844f7a2194a2654 else 0)) else (if j < 685 then (if j = 684 then 0x80001fbc4a719b77da57814ffa6d87a2252 else 0) else (if j = 685 then 0x80001ab0fd8d56b97e5385cfd9cd92a6252 else 0)))) else (if j < 718 then (if j < 715 then (if j < 714 then (if j = 687 then 0x800018a13e9c5599f24c861059859aa6e50 else 0) else (if j = 714 then 0x80098ffc955ddf572a3c7e146a0da697a3b else 0)) else (if j < 716 then (if j = 715 then 0x80001d04978d9518a27680ce2a3d90a5e66 else 0) else (if j = 716 then 0x80001da86d879818ae5e828eca5586a6657 else 0))) else (if j < 778 then (if j < 723 then (if j = 718 then 0x80031ffc427119f7c26d7cd01a5d94a1a5c else 0) else (if j = 723 then 0x80045ffc73669d1792427c924a55969ce4d else 0)) else (if j < 780 then (if j = 778 then 0x8000186d754c25b67f4b906d1762385e95c else 0) else (if j = 780 then 0x800017d56b63280603198e6c3766425c572 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 215 oHint uHint (215+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 215 oHint uHint (215+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 215 oHint uHint (215+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 215 oHint uHint (215+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 215 oHint uHint (215+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 215 oHint uHint (215+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 215 oHint uHint (215+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 215 oHint uHint (215+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 215 oHint uHint (215+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 215 oHint uHint (215+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 215 oHint uHint (215+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 215 oHint uHint (215+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 215 oHint uHint (215+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 215 oHint uHint (215+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 215 oHint uHint (215+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 215 oHint uHint (215+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 215 oHint uHint (215+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 215 oHint uHint (215+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 215 oHint uHint (215+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 215 oHint uHint (215+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 215 oHint uHint (215+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 215 oHint uHint (215+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 215 oHint uHint (215+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 215 oHint uHint (215+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 215 oHint uHint (215+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 215 oHint uHint (215+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 215 oHint uHint (215+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 215 oHint uHint (215+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 215 oHint uHint (215+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 215 oHint uHint (215+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 215 oHint uHint (215+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 215 oHint uHint (215+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 215 oHint uHint (215+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 215 oHint uHint (215+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 215 oHint uHint (215+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 215 oHint uHint (215+k)) 560 8 := by
  decide +kernel


theorem checked : Rows 215 216 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272))))) (append_segment (append_segment (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416)))) (append_segment (append_segment (append_segment pass432 pass448) (append_segment pass464 pass480)) (append_segment (append_segment pass496 pass512) (append_segment pass528 (append_segment pass544 pass560))))))

end Row215

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
