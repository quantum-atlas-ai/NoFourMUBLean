import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row160

private def oHint (j : Nat) : Nat := (if j < 326 then (if j < 314 then (if j < 200 then (if j < 198 then (if j < 197 then (if j = 196 then 0x4c5eeadc90679f5b766299229a0dfcbd001 else 0) else (if j = 197 then 0x4cdf2a28826721fb6679992389cdf4bf001 else 0)) else (if j < 199 then (if j = 198 then 0x4d9d4ab8a267614abe6c9422da1a04be001 else 0) else (if j = 199 then 0x4f5d9a547c69e3bab27b91a2fa160dbdc01 else 0))) else (if j < 204 then (if j < 201 then (if j = 200 then 0x4dde3a146364e33b868c992369d1fbbd401 else 0) else (if j = 201 then 0x4f5c8af09a62220a967991e1fa461abb801 else 0)) else (if j < 205 then (if j = 204 then 0x4f9d6aa85e64231b2e8893e27a2211bbc01 else 0) else (if j < 206 then (if j = 205 then 0x4d5d3b0c9063df7b626c98621a2e09ba801 else 0) else (if j = 206 then 0x4c9dfa94736a60eb826a9ae2f9e5f7bd801 else 0))))) else (if j < 321 then (if j < 317 then (if j < 316 then (if j = 314 then 0x90f0c803673b2928f0eb4233833e0cffcda else 0) else (if j = 316 then 0x8d3098d348356846a98a437223261affcdf else 0)) else (if j < 319 then (if j = 317 then 0x8eb108135540e357699f46f1d2d213ffcf4 else 0) else (if j < 320 then (if j = 319 then 0x9332773776372529f1203f72c2f617ffcf9 else 0) else (if j = 320 then 0x9632f813722de7e6fda03df2428e40ffcf3 else 0)))) else (if j < 323 then (if j < 322 then (if j = 321 then 0x8fb188bb5b2e26d621d34130e2ba3dffcf3 else 0) else (if j = 322 then 0x9071f7ff663ae1e6b1f145b0926633ffd07 else 0)) else (if j < 324 then (if j = 323 then 0x9031e827583724b789a13f30a2c22effd0e else 0) else (if j < 325 then (if j = 324 then 0x8f72374760421de831e94870a2821effd0c else 0) else (if j = 325 then 0x9874b7c37f2c25d725c838b1222255ffd20 else 0)))))) else (if j < 419 then (if j < 330 then (if j < 328 then (if j < 327 then (if j = 326 then 0x963348138830a4b661dc3cafd1fa63ffd21 else 0) else (if j = 327 then 0x8ef2574f72411cd7a60f486ee21e35ffd2a else 0)) else (if j < 329 then (if j = 328 then 0x90b2f75b693fdd5815f642efd2422affd33 else 0) else (if j = 329 then 0x88f0967f6a4b599c71224970f35df0ffd01 else 0))) else (if j < 416 then (if j < 331 then (if j = 330 then 0x8cb2365b614c56da95d24af032a606ffd1d else 0) else (if j = 331 then 0x913317cf6f3461e769e23daeb2424bffd37 else 0)) else (if j < 417 then (if j = 416 then 0x96f4f7739a2e222729f53f2f21be6dffd28 else 0) else (if j < 418 then (if j = 417 then 0x977566ef933a1dc7a217417001924dffd3d else 0) else (if j = 418 then 0x90b3d6af7d351e7a0da7416fa2a234ffd1c else 0))))) else (if j < 778 then (if j < 421 then (if j < 420 then (if j = 419 then 0x8b72b6df6441d9d8f610492e126628ffd30 else 0) else (if j = 420 then 0xa336760b9c47a0b9e15131acb116b4ffd6a else 0)) else (if j < 766 then (if j = 421 then 0x9cf6c567aa4558abdd7737ec71428dffd75 else 0) else (if j < 767 then (if j = 766 then 0xaeb090068d826f886e604f229eb6f0075e6 else 0) else (if j = 767 then 0xadb060068b852f38c6454e244e66ed0d1cd else 0)))) else (if j < 780 then (if j < 779 then (if j = 778 then 0xa87210067e94afe816334fa18ecb0c111ad else 0) else (if j = 779 then 0xad6fc006957fae186a7b50251e66c50b5e9 else 0)) else (if j < 781 then (if j = 780 then 0xa470f00673992f582a3050a35e72f319999 else 0) else (if j < 782 then (if j = 781 then 0xac32d006988870982a3c45a38f6b04055c5 else 0) else (if j = 782 then 0xa9f140068a8b2f38564947662ef2e40e1ae else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 465 then (if j < 305 then (if j < 297 then (if j < 293 then (if j < 232 then (if j < 231 then (if j = 229 then 0x8038098bff46da45f162627b359555ba121 else 0) else (if j = 231 then 0x8036a873ff475e06255d647a45ed54b5d24 else 0)) else (if j < 272 then (if j = 232 then 0x8036489bff501e15ad4f653a05e552b5d29 else 0) else (if j = 272 then 0x800015354fa68b088fee7c15e8f25e42b1a else 0))) else (if j < 295 then (if j < 294 then (if j = 293 then 0x80001a36459222d3f9bc9b28a6ee1f6c979 else 0) else (if j = 294 then 0x80001abe7898a991c96a9fa9f6b21767d78 else 0)) else (if j < 296 then (if j = 295 then 0x80001a625e99af626911a0a8f6721e65d95 else 0) else (if j = 296 then 0x80001a5687a2f360f4e1a06a363a1c65590 else 0)))) else (if j < 301 then (if j < 299 then (if j < 298 then (if j = 297 then 0x80001a2e98a570921cb39ea9f6be1863d87 else 0) else (if j = 298 then 0x800019ce6e9de7b3b93e9a2916fe1e69181 else 0)) else (if j < 300 then (if j = 299 then 0x80001a167895df4461a199a9d72a1e6b566 else 0) else (if j = 300 then 0x800019424f9a1446b60c93690772277215b else 0))) else (if j < 303 then (if j < 302 then (if j = 301 then 0x800019f26694a8b2f18599e986a21f6c582 else 0) else (if j = 302 then 0x80001a165d8d9b94ca0097a9871a2170561 else 0)) else (if j < 304 then (if j = 303 then 0x80001a6e648926f3499c9ce996a61f6ad7a else 0) else (if j = 304 then 0x80001a42a1972b92d9019e2ae6ba1a65974 else 0))))) else (if j < 378 then (if j < 334 then (if j < 332 then (if j < 306 then (if j = 305 then 0x8000193261945ed569bd94294722266f570 else 0) else (if j = 306 then 0x8000186e4aa2c4c9c25b8da907c63277d42 else 0)) else (if j < 333 then (if j = 332 then 0x80001a328091e704392e9da986f21e66578 else 0) else (if j = 333 then 0x8000195a59969dc6318f96689756266c174 else 0))) else (if j < 336 then (if j < 335 then (if j = 334 then 0x800019626e8e66751d5197e916e2246b582 else 0) else (if j = 335 then 0x8000199e6b91d516e5e09569577a286e559 else 0)) else (if j < 337 then (if j = 336 then 0x800018ce629cd15821df916907b22d6e95e else 0) else (if j = 337 then 0x8000199a9396a34541279aa8e746296417a else 0)))) else (if j < 415 then (if j < 400 then (if j < 399 then (if j = 378 then 0x800018c5558b68164e3a7c99f8c284839ae else 0) else (if j = 399 then 0x800019cb0751a826611e995c46864355e9d else 0)) else (if j < 401 then (if j = 400 then 0x8000191b264f6c75ad1f961b96aa52546a2 else 0) else (if j = 401 then 0x800019f7213fe996f5069a9cb67241536a2 else 0))) else (if j < 462 then (if j < 458 then (if j = 415 then 0x803ffbe9328d20f5763ac1a575b5db8dd21 else 0) else (if j = 458 then 0x800019d99b53e4677e7a9499c58dfe9c243 else 0)) else (if j < 463 then (if j = 462 then 0x800018d1d35420d6beeb92d99571dba1a5c else 0) else (if j = 463 then 0x8000182dd2665c870aff925a8555c2a5660 else 0)))))) else (if j < 502 then (if j < 494 then (if j < 490 then (if j < 488 then (if j < 487 then (if j = 465 then 0x80001861b15e9ee73eff92d99559cea1271 else 0) else (if j = 487 then 0x803ff87dbffaa0472079a4dbb346885470e else 0)) else (if j < 489 then (if j = 488 then 0x803ff8e213e32326686aa3d9e3be9f48f26 else 0) else (if j = 489 then 0x803ff969abe360780872a35bd396784f322 else 0))) else (if j < 492 then (if j < 491 then (if j = 490 then 0x803ff86997ece4f82052a9da63868b4cb1b else 0) else (if j = 491 then 0x803ff80defd8e647547c9e1ae39e7955728 else 0)) else (if j < 493 then (if j = 492 then 0x803ff8fa01c9231674d99edae3e68c4e31d else 0) else (if j = 493 then 0x803ff905bfce24779ca6a899f3ea9645b1c else 0)))) else (if j < 498 then (if j < 496 then (if j < 495 then (if j = 494 then 0x803ff7d1a0dd63f724f8a0dc0366795b302 else 0) else (if j = 495 then 0x803ff709cfe5e706acc7a41a63769156708 else 0)) else (if j < 497 then (if j = 496 then 0x803ff7f1a3ec62e690e9a9dad3669f50af6 else 0) else (if j = 497 then 0x803ff7e218c6e85620d1a318e3fea44a71c else 0))) else (if j < 500 then (if j < 499 then (if j = 498 then 0x803ff8555dcfe6f8e0b1a55b33b26c53317 else 0) else (if j = 499 then 0x803ff81d35e2243880e5aa5ba37a7e532f9 else 0)) else (if j < 501 then (if j = 500 then 0x803ff6b1b6cdea372cfe9f9aa396765d709 else 0) else (if j = 501 then 0x803ff73596d02a27f4c7a91973c28f4eb0e else 0))))) else (if j < 638 then (if j < 551 then (if j < 509 then (if j < 508 then (if j = 502 then 0x803ff7cd95c7a706f536a65a73d29351ef4 else 0) else (if j = 508 then 0x800018e1b45e1e37d6c492da1575d7a2e53 else 0)) else (if j < 548 then (if j = 509 then 0x800019198553a16826c693991579e59e664 else 0) else (if j = 548 then 0x8000188d66a566d709b257e8191e11b30fb else 0))) else (if j < 636 then (if j < 553 then (if j = 551 then 0x80001789fda1e34891424e29095a0cb60fc else 0) else (if j = 553 then 0x8000197d53a32207adb758a7c93a00b4501 else 0)) else (if j < 637 then (if j = 636 then 0x80001866a1875dc4be1e74a968a13084630 else 0) else (if j = 637 then 0x800018aa879759150e216ee908d53789e21 else 0)))) else (if j < 645 then (if j < 643 then (if j < 642 then (if j = 638 then 0x800018e2bf78207521da78aa2875358062b else 0) else (if j = 642 then 0x8000186a788e9a451e4a7168a8b13d85e30 else 0)) else (if j < 644 then (if j = 643 then 0x8000182a4c9b1775de526b2808ed4f8c617 else 0) else (if j = 644 then 0x800018ba679ed4f5165f6c2838d5418a22c else 0))) else (if j < 708 then (if j < 707 then (if j = 645 then 0x80001922af805cc4ba0f77a968893280238 else 0) else (if j = 707 then 0x800017ce8d989a449a556de948d53189a28 else 0)) else (if j < 709 then (if j = 708 then 0x8000181a62aad1b5627e64a819254b8e61c else 0) else (if j = 709 then 0x8000172a529d1885828869e838ed4b8d219 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 160 oHint uHint (160+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 160 oHint uHint (160+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 160 oHint uHint (160+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 160 oHint uHint (160+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 160 oHint uHint (160+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 160 oHint uHint (160+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 160 oHint uHint (160+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 160 oHint uHint (160+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 160 oHint uHint (160+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 160 oHint uHint (160+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 160 oHint uHint (160+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 160 oHint uHint (160+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 160 oHint uHint (160+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 160 oHint uHint (160+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 160 oHint uHint (160+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 160 oHint uHint (160+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 160 oHint uHint (160+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 160 oHint uHint (160+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 160 oHint uHint (160+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 160 oHint uHint (160+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 160 oHint uHint (160+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 160 oHint uHint (160+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 160 oHint uHint (160+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 160 oHint uHint (160+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 160 oHint uHint (160+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 160 oHint uHint (160+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 160 oHint uHint (160+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 160 oHint uHint (160+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 160 oHint uHint (160+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 160 oHint uHint (160+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 160 oHint uHint (160+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 160 oHint uHint (160+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 160 oHint uHint (160+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 160 oHint uHint (160+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 160 oHint uHint (160+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 160 oHint uHint (160+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 160 oHint uHint (160+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 160 oHint uHint (160+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 160 oHint uHint (160+k)) 608 15 := by
  decide +kernel


theorem checked : Rows 160 161 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288))))) (append_segment (append_segment (append_segment (append_segment pass304 pass320) (append_segment pass336 (append_segment pass352 pass368))) (append_segment (append_segment pass384 pass400) (append_segment pass416 (append_segment pass432 pass448)))) (append_segment (append_segment (append_segment pass464 pass480) (append_segment pass496 (append_segment pass512 pass528))) (append_segment (append_segment pass544 pass560) (append_segment pass576 (append_segment pass592 pass608))))))

end Row160

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
