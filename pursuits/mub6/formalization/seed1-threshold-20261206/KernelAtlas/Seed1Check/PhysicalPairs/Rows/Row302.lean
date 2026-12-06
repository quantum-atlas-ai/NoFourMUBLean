import KernelAtlas.Seed1Check.PhysicalPairs.ThresholdBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row302

private def oHint (j : Nat) : Nat := (if j < 476 then (if j < 467 then (if j < 388 then (if j < 386 then (if j < 385 then (if j = 384 then 0x3ab193943a9d5b8ffec67306df6d1d86ec3 else 0) else (if j = 385 then 0x39f0b4244e9f192ffeae6e460f8143862bb else 0)) else (if j < 387 then (if j = 386 then 0x37af43508c95d9fffebe78459f153887eb9 else 0) else (if j = 387 then 0x376f1404799c191ffe9873c59f714389ea1 else 0))) else (if j < 421 then (if j < 420 then (if j = 388 then 0x3671339833991c4ffed175069f390f87ad9 else 0) else (if j = 420 then 0x7af1a98eee371c85c68d936864982778bff else 0)) else (if j < 466 then (if j = 421 then 0x7d71b907013557e656cb8b6a14b83f723ff else 0) else (if j = 466 then 0x34edc3a476a0185ffeaf77055f9d607c2a8 else 0)))) else (if j < 471 then (if j < 469 then (if j < 468 then (if j = 467 then 0x32ef73b0309e5adffed17405bf7d357aee5 else 0) else (if j = 468 then 0x326fc3e419a31b4ffebf73461ff5227f6c6 else 0)) else (if j < 470 then (if j = 469 then 0x31edf42c58a0189ffea77244efbd537e2be else 0) else (if j = 470 then 0x326c73749e96983ffebd7a046f29687bebf else 0))) else (if j < 473 then (if j < 472 then (if j = 471 then 0x326b3394b598d81ffe977bc44f557280293 else 0) else (if j = 472 then 0x2f2ff3e8309a9b4ffeca7344df9916842eb else 0)) else (if j < 474 then (if j = 473 then 0x322e72e0619a1bbffed67cc5ff51217eece else 0) else (if j < 475 then (if j = 474 then 0x2dad53b4669c1a3ffeac79445fcd2c836b9 else 0) else (if j = 475 then 0x2cebe2a497971a8ffed17f83ef81377dec6 else 0)))))) else (if j < 654 then (if j < 646 then (if j < 582 then (if j < 580 then (if j = 476 then 0x2aece3484ea0da0fded878041ffd31772e3 else 0) else (if j = 580 then 0x75c71da9435e099e8d94ce54166833ffdc3 else 0)) else (if j < 583 then (if j = 582 then 0x7d06ad755d6048ef9947d515e55444ffdbc else 0) else (if j = 583 then 0x7ac81dad6067473e8977c71485ec41ffdea else 0))) else (if j < 651 then (if j < 650 then (if j = 646 then 0x78067d9915658eee655ed196359801fca07 else 0) else (if j = 650 then 0x81090d3d43650e8e1d62c4d775b829ffde6 else 0)) else (if j < 652 then (if j = 651 then 0x87076d4166614c7ef538c9d835085fffdbc else 0) else (if j < 653 then (if j = 652 then 0x8286ed45525b8d0ea56cca9745c860ffd97 else 0) else (if j = 653 then 0x878a2cf17f630a5ea961bf97c5c46effdaf else 0))))) else (if j < 659 then (if j < 656 then (if j < 655 then (if j = 654 then 0x84c96d5d666acc8de54fbd57457447ffdfb else 0) else (if j = 655 then 0x83cb4d3d756d087df17bb59676084fffdfb else 0)) else (if j < 657 then (if j = 656 then 0x8d0baccd8d670a8e4961b31885c884ffdbc else 0) else (if j = 657 then 0x904c7ca1946bca4ed134b499954c76ffdd1 else 0))) else (if j < 663 then (if j < 661 then (if j = 659 then 0x7137c101159c1e7977ff2f17ef2df26ea4e else 0) else (if j = 661 then 0x6eb780e9209d9ed937ff34982ed1bb6fe7d else 0)) else (if j < 669 then (if j = 663 then 0x74bab0ad0a9520e9d3ff24579fa1e17ca3a else 0) else (if j < 744 then (if j = 669 then 0x6d3980752e9b60593bff2c97cf81b575a67 else 0) else (if j = 744 then 0x51288c55b45696f1bbffc561853d1c31ba3 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 434 then (if j < 347 then (if j < 342 then (if j < 340 then (if j < 339 then (if j = 338 then 0x803ff6c6576ce13bc1329d16b7b81d9f79e else 0) else (if j = 339 then 0x803ff81248619e8b41699b5567fc399df93 else 0)) else (if j < 341 then (if j = 340 then 0x803ff842ae5f1b9ba1139d14a7c8489f38e else 0) else (if j = 341 then 0x803f8645fb65a47c696fa016d840019ef8e else 0))) else (if j < 344 then (if j < 343 then (if j = 342 then 0x803ff7a64549e0fcbd5c9f95483c2799f97 else 0) else (if j = 343 then 0x803ff68a8d605bfc7d60a594f8003798388 else 0)) else (if j < 345 then (if j = 344 then 0x803ff7f25255df7bf159989647b044963b7 else 0) else (if j < 346 then (if j = 345 then 0x803ff6d6cc605c8c65079fd5e78c449839c else 0) else (if j = 346 then 0x803ff7da694d9adc4d9c9f94c804608ff9b else 0))))) else (if j < 422 then (if j < 363 then (if j < 360 then (if j = 347 then 0x803ff7d288509eac19409a15a8307f95362 else 0) else (if j = 360 then 0x8000167eaf94d4ba357d70e5091cfbaa5fb else 0)) else (if j < 366 then (if j = 363 then 0x8000155aa698588a996b7424b928edaddf1 else 0) else (if j = 366 then 0x800016de8390566a9d6e7363f918f2b11f4 else 0))) else (if j < 427 then (if j < 425 then (if j = 422 then 0x803ff78dcb50a3cc4db49a56a84c2b96b9e else 0) else (if j = 425 then 0x803bdffd81511f483543f6d8b54d5a4dab5 else 0)) else (if j < 430 then (if j = 427 then 0x803d6ffd0b779a27a990fed7b4d5a2436a9 else 0) else (if j < 432 then (if j = 430 then 0x803beffd0a695d281d7ff79915258245ab3 else 0) else (if j = 432 then 0x803c3ffceb761868a993f758a50d96412c0 else 0)))))) else (if j < 542 then (if j < 537 then (if j < 438 then (if j < 435 then (if j = 434 then 0x803d7ffccd7ad8b7f5c3fb985501a5416a9 else 0) else (if j = 435 then 0x803c1ffc9b7e597865bff59985199c3e2bd else 0)) else (if j < 536 then (if j = 438 then 0x803e6fec65a213d77df8ffd7f49ddc362b0 else 0) else (if j = 536 then 0x800015e673c24fe839fd9c1aba304081b15 else 0))) else (if j < 539 then (if j < 538 then (if j = 537 then 0x803ffc5a0d5cd5a476f54caad734cedde10 else 0) else (if j = 538 then 0x803ffb05e1505db47f2450aa7784b0e31fe else 0)) else (if j < 540 then (if j = 539 then 0x803ffb6da56e5d63fef5542ae71c97e321c else 0) else (if j < 541 then (if j = 540 then 0x803ffbca08675c138ec751a916e8bbe6a1b else 0) else (if j = 541 then 0x803ffa556e5f5ff52f37562b3788a0e15f3 else 0))))) else (if j < 558 then (if j < 556 then (if j < 554 then (if j = 542 then 0x803ff9e1d6642353f2f154e9376c87e861b else 0) else (if j = 554 then 0x803ffae640501a051ae34ba9a790cedd612 else 0)) else (if j < 557 then (if j = 556 then 0x803ff921e94ee2a5431b51aa07f090e120e else 0) else (if j = 557 then 0x803ffa9602515d752ef353687740e2e59e7 else 0))) else (if j < 630 then (if j < 559 then (if j = 558 then 0x803ff9fe0667619452b254e7c728afe7e1c else 0) else (if j = 559 then 0x803ff8a1df5723e5aaf657281794bbe59f2 else 0)) else (if j < 631 then (if j = 630 then 0x8000172df463afd5027966e45592f97d1ce else 0) else (if j < 780 then (if j = 631 then 0x800018b9e33eb546d1f1666455a3017d5c3 else 0) else (if j = 780 then 0x800017fd598aa204fb2173d6f9ca0c945f2 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 302 oHint uHint (302+k)) 0 16 := by
  exact threshold_segment 302 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 302 oHint uHint (302+k)) 16 16 := by
  exact threshold_segment 302 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 302 oHint uHint (302+k)) 32 16 := by
  exact threshold_segment 302 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 302 oHint uHint (302+k)) 48 16 := by
  exact threshold_segment 302 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 302 oHint uHint (302+k)) 64 16 := by
  exact threshold_segment 302 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 302 oHint uHint (302+k)) 80 16 := by
  exact threshold_segment 302 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 302 oHint uHint (302+k)) 96 16 := by
  exact threshold_segment 302 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 302 oHint uHint (302+k)) 112 16 := by
  exact threshold_segment 302 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 302 oHint uHint (302+k)) 128 16 := by
  exact threshold_segment 302 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 302 oHint uHint (302+k)) 144 16 := by
  exact threshold_segment 302 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 302 oHint uHint (302+k)) 160 16 := by
  exact threshold_segment 302 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 302 oHint uHint (302+k)) 176 16 := by
  exact threshold_segment 302 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 302 oHint uHint (302+k)) 192 16 := by
  exact threshold_segment 302 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 302 oHint uHint (302+k)) 208 16 := by
  exact threshold_segment 302 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 302 oHint uHint (302+k)) 224 16 := by
  exact threshold_segment 302 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 302 oHint uHint (302+k)) 240 16 := by
  exact threshold_segment 302 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 302 oHint uHint (302+k)) 256 16 := by
  exact threshold_segment 302 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 302 oHint uHint (302+k)) 272 16 := by
  exact threshold_segment 302 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 302 oHint uHint (302+k)) 288 16 := by
  exact threshold_segment 302 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 302 oHint uHint (302+k)) 304 16 := by
  exact threshold_segment 302 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 302 oHint uHint (302+k)) 320 16 := by
  exact threshold_segment 302 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 302 oHint uHint (302+k)) 336 16 := by
  exact threshold_segment 302 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 302 oHint uHint (302+k)) 352 16 := by
  exact threshold_segment 302 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 302 oHint uHint (302+k)) 368 16 := by
  exact threshold_segment 302 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 302 oHint uHint (302+k)) 384 16 := by
  exact threshold_segment 302 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 302 oHint uHint (302+k)) 400 16 := by
  exact threshold_segment 302 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 302 oHint uHint (302+k)) 416 16 := by
  exact threshold_segment 302 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 302 oHint uHint (302+k)) 432 16 := by
  exact threshold_segment 302 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 302 oHint uHint (302+k)) 448 16 := by
  exact threshold_segment 302 oHint uHint 448 16 (by decide) (by decide) (by decide +kernel)


private theorem pass464 :
    segment (fun k => checkPair 302 oHint uHint (302+k)) 464 16 := by
  exact threshold_segment 302 oHint uHint 464 16 (by decide) (by decide) (by decide +kernel)


private theorem pass480 :
    segment (fun k => checkPair 302 oHint uHint (302+k)) 480 1 := by
  exact threshold_segment 302 oHint uHint 480 1 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 302 303 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224)))) (append_segment (append_segment (append_segment (append_segment pass240 pass256) (append_segment pass272 pass288)) (append_segment (append_segment pass304 pass320) (append_segment pass336 pass352))) (append_segment (append_segment (append_segment pass368 pass384) (append_segment pass400 pass416)) (append_segment (append_segment pass432 pass448) (append_segment pass464 pass480)))))

end Row302

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
