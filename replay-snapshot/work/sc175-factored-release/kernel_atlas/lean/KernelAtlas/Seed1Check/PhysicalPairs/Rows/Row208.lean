import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row208

private def oHint (j : Nat) : Nat := (if j < 644 then (if j < 495 then (if j < 491 then (if j < 489 then (if j < 488 then (if j = 487 then 0xbc14cffd33995b7938779f5233e21fe09d3 else 0) else (if j = 488 then 0xbc54cffd5292dbb96862a8cfc3fe2ae01c4 else 0)) else (if j < 490 then (if j = 489 then 0xbf956ffd2c951b8a1057a811c3ee02e21cc else 0) else (if j = 490 then 0xbd15effd238c9e69c465a051442611e51c9 else 0))) else (if j < 493 then (if j < 492 then (if j = 491 then 0xc315effd1c959c8a5844acd043a210e39d1 else 0) else (if j = 492 then 0xc7957ffd32931a69fc73b6cf638e15e55af else 0)) else (if j < 494 then (if j = 493 then 0xc2d62ffd2d879d39f079ac8fe40210e7daf else 0) else (if j = 494 then 0xc9568ffcfb971b19f491acd1b34a0ee7dc1 else 0)))) else (if j < 499 then (if j < 497 then (if j < 496 then (if j = 495 then 0xc4170ffd18931ba99891a751434e28e49cf else 0) else (if j = 496 then 0xc2d5fffd20915bb900b4a41183aa2ae6db5 else 0)) else (if j < 498 then (if j = 497 then 0xc696bffd2f8bdc19dc7fb34e937a2ce69b4 else 0) else (if j = 498 then 0xc757dffcec8addeabc6eab51a3a5efea1c6 else 0))) else (if j < 501 then (if j < 500 then (if j = 499 then 0xc7173ffcee8d1d4a009da59243a202ec1b9 else 0) else (if j = 500 then 0xcc98cffce4901c0a9c8bb090f2e60fe95d1 else 0)) else (if j < 502 then (if j = 501 then 0xc6582ffcff851e6a388ca9d063a210eb1bd else 0) else (if j = 502 then 0xcd582ffcf78b5bc9f8b8b350834215ec5a4 else 0))))) else (if j < 769 then (if j < 763 then (if j < 711 then (if j < 708 then (if j = 644 then 0x93f40d307ad841048fbeffc650efa761645 else 0) else (if j = 708 then 0x99f48d7873c9c014f7e2ff8470b3d16da19 else 0)) else (if j < 712 then (if j = 711 then 0xbcca573a9063fff6607ae5ee47965b32864 else 0) else (if j = 712 then 0xb54686cb1549fff6607acf3658463523076 else 0))) else (if j < 765 then (if j < 764 then (if j = 763 then 0xc5cc07eeaf5cfff71021feeaa6867d2ec6a else 0) else (if j = 764 then 0xc3d0e8ba2469bc274873ffe4d6427a40895 else 0)) else (if j < 768 then (if j = 765 then 0xc5109932bb427d875846ffe665ce9437ca0 else 0) else (if j = 768 then 0xc08a7796f2533ff7181bf12f970e5b26c72 else 0)))) else (if j < 773 then (if j < 771 then (if j < 770 then (if j = 769 then 0xc5cdc819fc747ff68886fe27b6fe6c3e055 else 0) else (if j = 770 then 0xc14b77d69d573ff6e05cf12df776442ec6a else 0)) else (if j < 772 then (if j = 771 then 0xbfcbd6f6cf513ff6c881e2b0a762582e06d else 0) else (if j = 772 then 0xc68e176ec14f3ff7385efaab569a842ec65 else 0))) else (if j < 775 then (if j < 774 then (if j = 773 then 0xc54cc7cae34a3ff78029f92ea6e65326c74 else 0) else (if j = 774 then 0xbf08f753303dfff7443ae435578a3a1c076 else 0)) else (if j < 776 then (if j = 775 then 0xc48da74e8a61bff69c78ecec86da7038068 else 0) else (if j < 777 then (if j = 776 then 0xc7d018425b617ed74852ffe8f6865f39079 else 0) else (if j = 777 then 0xc69158d29a58bce79421ffe7d5ea6f3989f else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 440 then (if j < 265 then (if j < 234 then (if j < 231 then (if j < 230 then (if j = 229 then 0x8000192262632318318d8add46363d7865d else 0) else (if j = 230 then 0x800018720c6de3b8ddae821c463e4e7e263 else 0)) else (if j < 232 then (if j = 231 then 0x800017b65663e828898a80dc66ae477be5d else 0) else (if j < 233 then (if j = 232 then 0x800017de46712838057b839be69e5c78a58 else 0) else (if j = 233 then 0x8000189dfb7861c885c0861ba622567ca62 else 0)))) else (if j < 237 then (if j < 235 then (if j = 234 then 0x800017563070e59869c3821b26a6497de62 else 0) else (if j < 236 then (if j = 235 then 0x800018021c80e4c80194879ae662627a657 else 0) else (if j = 236 then 0x8000169df186653879dd809976aa5f80a60 else 0))) else (if j < 239 then (if j = 237 then 0x800017725e78a667a594885ae6b65079a56 else 0) else (if j < 240 then (if j = 239 then 0x800016c1b07e66291dfc799a16926282e69 else 0) else (if j = 240 then 0x80001661d27a295929cd775a36d26382a62 else 0))))) else (if j < 398 then (if j < 313 then (if j < 309 then (if j = 265 then 0x800015c9d58e68c879d67dd927823f8723f else 0) else (if j < 310 then (if j = 309 then 0x8039f65fc9541c398d2967bff53de746e18 else 0) else (if j = 310 then 0x803a271bc156a228a8d360fff55dea48e20 else 0))) else (if j < 315 then (if j = 313 then 0x8039a6179c616dc9f40183b8740dfc4a251 else 0) else (if j < 329 then (if j = 315 then 0x803634dfb763e12dd80180f6d476094c647 else 0) else (if j = 329 then 0x803ff487ce79c1fcddd774ff82363e34e9a else 0)))) else (if j < 401 then (if j < 399 then (if j = 398 then 0x800016199198a6272e5a875658a66560a6e else 0) else (if j < 400 then (if j = 399 then 0x80001621cf85e877922a8515d8827265e69 else 0) else (if j = 400 then 0x80001581c980ac77aa288454c8968a64a66 else 0))) else (if j < 402 then (if j = 401 then 0x80001621d272ab18860f83d538628268e64 else 0) else (if j < 421 then (if j = 402 then 0x800014f1aa8f6987ae5e86d4b8ca6d6466a else 0) else (if j = 421 then 0x803c56e71a83401507e36e35a362185569e else 0)))))) else (if j < 514 then (if j < 481 then (if j < 478 then (if j < 477 then (if j = 440 then 0x803ff57d966a5be8977f601bf921846ef38 else 0) else (if j = 477 then 0x800016e1608e6557d26a89d6c86e665da75 else 0)) else (if j < 479 then (if j = 478 then 0x800015f5778ea8c74a7789d5988a725d676 else 0) else (if j < 480 then (if j = 479 then 0x800015cd7a8d26686e64879598a6656326d else 0) else (if j = 480 then 0x800015b57f842b087a3c855518a28163666 else 0)))) else (if j < 484 then (if j < 482 then (if j = 481 then 0x800016052ba1657716b88dd638a65b57281 else 0) else (if j < 483 then (if j = 482 then 0x80001650f691a8380eb08d95c88a6e5727d else 0) else (if j = 483 then 0x800015a58b79aa7872698a14987a7762a71 else 0))) else (if j < 485 then (if j = 484 then 0x800016613d83e6a8ba8b8c15a87a665e676 else 0) else (if j < 486 then (if j = 485 then 0x800014d1329429a822ae8b9488ce6c5c676 else 0) else (if j = 486 then 0x8000163d0f9a635802ca905628aa4c57e81 else 0))))) else (if j < 543 then (if j < 532 then (if j < 519 then (if j = 514 then 0x803ff8ce43572d7719947692986dddae255 else 0) else (if j < 531 then (if j = 519 then 0x803ffa2a234b6f95bdc0755228b1e2b4e2d else 0) else (if j = 531 then 0x8000170aac64a6f9ad299916b4d2be91dfc else 0))) else (if j < 533 then (if j = 532 then 0x8000176e4d676829316e97d6e516ad90206 else 0) else (if j < 534 then (if j = 533 then 0x800017026261e629c9849317452aa093a0d else 0) else (if j = 534 then 0x800017a2715be4a9c17f95d645469e9360d else 0)))) else (if j < 598 then (if j < 544 then (if j = 543 then 0x8000182e0858a7898db09456855a9693213 else 0) else (if j < 546 then (if j = 544 then 0x800017be276429497d679796f50aa594dfc else 0) else (if j = 546 then 0x800017fa5e64e84971339c1644deb3925fe else 0))) else (if j < 658 then (if j = 598 then 0x803ff8c21f3f2f5819bb7e129899c8b1a32 else 0) else (if j < 746 then (if j = 658 then 0x803ff564fd669d4967de649858d5678bf20 else 0) else (if j = 746 then 0x80035d3001cf9904aab94de7bac19f6f253 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 208 oHint uHint (208+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 208 oHint uHint (208+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 208 oHint uHint (208+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 208 oHint uHint (208+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 208 oHint uHint (208+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 208 oHint uHint (208+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 208 oHint uHint (208+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 208 oHint uHint (208+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 208 oHint uHint (208+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 208 oHint uHint (208+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 208 oHint uHint (208+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 208 oHint uHint (208+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 208 oHint uHint (208+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 208 oHint uHint (208+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 208 oHint uHint (208+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 208 oHint uHint (208+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 208 oHint uHint (208+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 208 oHint uHint (208+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 208 oHint uHint (208+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 208 oHint uHint (208+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 208 oHint uHint (208+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 208 oHint uHint (208+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 208 oHint uHint (208+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 208 oHint uHint (208+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 208 oHint uHint (208+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 208 oHint uHint (208+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 208 oHint uHint (208+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 208 oHint uHint (208+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 208 oHint uHint (208+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 208 oHint uHint (208+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 208 oHint uHint (208+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 208 oHint uHint (208+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 208 oHint uHint (208+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 208 oHint uHint (208+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 208 oHint uHint (208+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 208 oHint uHint (208+k)) 560 15 := by
  decide +kernel


theorem checked : Rows 208 209 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272))))) (append_segment (append_segment (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416)))) (append_segment (append_segment (append_segment pass432 pass448) (append_segment pass464 pass480)) (append_segment (append_segment pass496 pass512) (append_segment pass528 (append_segment pass544 pass560))))))

end Row208

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
