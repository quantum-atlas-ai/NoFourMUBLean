import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row207

private def oHint (j : Nat) : Nat := (if j < 502 then (if j < 494 then (if j < 490 then (if j < 488 then (if j = 487 then 0xbc950ffd189c1bd9bc6196d34441f7e39e8 else 0) else (if j < 489 then (if j = 488 then 0xbd14effd38959c39f049a0d0c44e04e31d9 else 0) else (if j = 489 then 0xc0157ffd0e979c2a9441a012c44dd9e55e0 else 0))) else (if j < 492 then (if j < 491 then (if j = 490 then 0xbdd63ffd098edeba445398926475ebe75df else 0) else (if j = 491 then 0xc3d5cffcfc97dd9ae429a451240de8e71e4 else 0)) else (if j < 493 then (if j = 492 then 0xc8956ffd0e951b5a985baed063e5ece8dc5 else 0) else (if j = 493 then 0xc3d65ffd0e89ddba8065a5110445e8ea5c6 else 0)))) else (if j < 498 then (if j < 496 then (if j < 495 then (if j = 494 then 0xca569ffcd5991bfa947ca412c3a9e4eb5d7 else 0) else (if j = 495 then 0xc5572ffcfa951c3a307b9e92539e01e81e6 else 0)) else (if j < 497 then (if j = 496 then 0xc3d65ffd03939be998a19bd2b3ee03e99cf else 0) else (if j = 497 then 0xc816cffd108d5cda7c67ab8f93b605ea5ca else 0))) else (if j < 500 then (if j < 499 then (if j = 498 then 0xc857fffcca8c9eab485ca3d2c3f9c6ec9dc else 0) else (if j = 499 then 0xc7d79ffccf8e9daa908e9dd383edd7ee5d3 else 0)) else (if j < 501 then (if j = 500 then 0xce18cffcbd911d1b4476a792133de5ed1e8 else 0) else (if j = 501 then 0xc7985ffcdf869eeacc7aa25183e5eaed9d4 else 0))))) else (if j < 770 then (if j < 764 then (if j < 712 then (if j < 711 then (if j = 502 then 0xcf185ffcd08c5c6aa8a6abd1b379ecef9bd else 0) else (if j = 711 then 0xbf4ad7ca6f6a7ff5f876efabd74a5c3945d else 0)) else (if j < 763 then (if j = 712 then 0xb908176ad956fff60072dbb1d802333086b else 0) else (if j = 763 then 0xc40d28769061fe86bc37ffe8f6367a3687c else 0))) else (if j < 768 then (if j < 765 then (if j = 764 then 0xc191e9420f6abaa6fc8cffe3e5de7a45cab else 0) else (if j = 765 then 0xc39189aea0453c37105dffe5656a943dcb3 else 0)) else (if j < 769 then (if j = 768 then 0xc28af806d05abff6c019f92d76b65b2dc6e else 0) else (if j = 769 then 0xc38f48ade477fdf6449dffe5c69e6c44c6c else 0)))) else (if j < 774 then (if j < 772 then (if j < 771 then (if j = 770 then 0xc40c78626e603ff6805afc6b37024836864 else 0) else (if j = 771 then 0xc24cc766a65afff6707cebadf70a5a36069 else 0)) else (if j < 773 then (if j = 772 then 0xc78ec7d6a255ff76f063ffe9b6268834c6c else 0) else (if j = 773 then 0xc64df822b6553f67382fffec266e562fc79 else 0))) else (if j < 776 then (if j < 775 then (if j = 774 then 0xc1ca87baf84bfff6f035eef177263c28471 else 0) else (if j = 775 then 0xc68df7ca7166fff63875f4aae686733c866 else 0)) else (if j < 777 then (if j = 776 then 0xc51178b23e673cd7006effe736225f40492 else 0) else (if j = 777 then 0xc3d24946895a3b77443bffe6e586723e4b4 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 477 then (if j < 313 then (if j < 289 then (if j < 265 then (if j < 228 then (if j < 226 then (if j = 215 then 0x80001996609be7c570f2806639366b54198 else 0) else (if j = 226 then 0x800019c2ad8da94534ca856659526c52982 else 0)) else (if j < 251 then (if j = 228 then 0x80001986758f6b54651f8325f92a7556183 else 0) else (if j = 251 then 0x8000145bbd75dfd3ce64cc9ab681fc5c20e else 0))) else (if j < 271 then (if j < 269 then (if j = 265 then 0x80001581d78d68c8a1df7b58c79e4a86e3e else 0) else (if j = 269 then 0x800017f1b466d7da669a655b46c1afaf2a8 else 0)) else (if j < 287 then (if j = 271 then 0x8000174d8868db8a5ead625b46f5acaf2ac else 0) else (if j = 287 then 0x800017417b78971ad6a8639b26d1a9b06b0 else 0)))) else (if j < 297 then (if j < 294 then (if j < 290 then (if j = 289 then 0x800016d1c289d1fb028068db7691b2adaa6 else 0) else (if j = 290 then 0x800018699a71d7aa467766db76c1b5ade9c else 0)) else (if j < 295 then (if j = 294 then 0x803ff7cd6d8a89fd5a83b9d5a6be9046a68 else 0) else (if j = 295 then 0x803ff7b11085123db660be96d6e66b41672 else 0))) else (if j < 303 then (if j < 301 then (if j = 297 then 0x803ff7a54e8eccfd3274c394466e764568a else 0) else (if j = 301 then 0x803ff5d9528a4c0e42c0b895572e8046669 else 0)) else (if j < 304 then (if j = 303 then 0x803ff7158179cc7e3e7eaf96e7568a43e6a else 0) else (if j < 310 then (if j = 304 then 0x803ff7c1a973481e0699bc1446c6824528b else 0) else (if j = 310 then 0x8039a717bb57a41868c64ebff611b759e2c else 0)))))) else (if j < 398 then (if j < 355 then (if j < 329 then (if j < 315 then (if j = 313 then 0x803a764bab5eef6934016b3ac471bc5ca6a else 0) else (if j = 315 then 0x803734fbc961a26d40016bb904d1cf5ca5d else 0)) else (if j < 337 then (if j = 329 then 0x803ee4f7b978c40b920254fff345e5536b0 else 0) else (if j = 337 then 0x803ff6cd868680bfdaafc314668a8d41280 else 0))) else (if j < 357 then (if j < 356 then (if j = 355 then 0x8008b58691925cbfe00166a658d1a8981d4 else 0) else (if j = 356 then 0x8003263a9f8cdb9f980164e738e1869d5d6 else 0)) else (if j < 358 then (if j = 357 then 0x800015eea994995f80165ae889418ca19ba else 0) else (if j < 366 then (if j = 358 then 0x80064562b686d9effc3865a778c9959b5ce else 0) else (if j = 366 then 0x800018aa7f8596fa493971e8887570991c8 else 0))))) else (if j < 402 then (if j < 400 then (if j < 399 then (if j = 398 then 0x800015f5a098e5b7664d76d698f64b7166f else 0) else (if j = 399 then 0x80001601dc86e7d7c61d745628d65876669 else 0)) else (if j < 401 then (if j = 400 then 0x8000155dd9822bb7d21c735538ea6f75667 else 0) else (if j = 401 then 0x80001609e2746a48aa017295c8b66779a65 else 0))) else (if j < 440 then (if j < 421 then (if j = 402 then 0x800014d1b79068f7d652771509165474a6b else 0) else (if j = 421 then 0x803cf7172981801453fc5eb7a366015e6ae else 0)) else (if j < 441 then (if j = 440 then 0x803ff58d9966de1857726099d9f96478b1e else 0) else (if j < 442 then (if j = 441 then 0x8000163a87905b9e5c5b60a6e8f991a25c5 else 0) else (if j = 442 then 0x800015e68e9a177de8a258e7d949a2a2dad else 0))))))) else (if j < 546 then (if j < 485 then (if j < 481 then (if j < 479 then (if j < 478 then (if j = 477 then 0x800016bd738ea4c7fe5a789728be4b6f276 else 0) else (if j = 478 then 0x800015d1888f6837726a78d5f8da586ea76 else 0)) else (if j < 480 then (if j = 479 then 0x800015ad8b8e25e892547695f8f6497466f else 0) else (if j = 480 then 0x8000159592856a489e2e73d598f26674a67 else 0))) else (if j < 483 then (if j < 482 then (if j = 481 then 0x800015d93da1a5073eab7d1688ee4068a82 else 0) else (if j = 482 then 0x800016290d9267982ea27c1648d2536927f else 0)) else (if j < 484 then (if j = 483 then 0x800015819d7b69d88e5c795518c65d73671 else 0) else (if j = 484 then 0x8000163952852608da7b7ad628c24c6fe77 else 0)))) else (if j < 531 then (if j < 514 then (if j < 486 then (if j = 485 then 0x800014a94595291842a17ad4e91a516da77 else 0) else (if j = 486 then 0x80001615239ae2e826bc80d688e23668681 else 0)) else (if j < 519 then (if j = 514 then 0x803ff8fe3b57ae2709866053398986c1669 else 0) else (if j = 519 then 0x803ffa56194cafe5b5b561d2c9ad94c4e41 else 0))) else (if j < 534 then (if j < 533 then (if j = 531 then 0x8000172e9361a589e14e8a16c5a2859b219 else 0) else (if j = 533 then 0x8000172e475ee4e9f9a7849735fe649ce29 else 0)) else (if j < 543 then (if j = 534 then 0x800017d258592339eda38796461a639c628 else 0) else (if j < 544 then (if j = 543 then 0x8000184df155e619bdd486568636599be2e else 0) else (if j = 544 then 0x800017d6106167d9b18d8bd715c6729ae16 else 0)))))) else (if j < 695 then (if j < 598 then (if j < 559 then (if j < 556 then (if j = 546 then 0x8000181a486226a99d5b8d5675b2789ae1a else 0) else (if j = 556 then 0x800016c60c5da6899dfe5c5c6811fd9a663 else 0)) else (if j < 560 then (if j = 559 then 0x8000155e437065d921fe57df4831ec9366d else 0) else (if j = 560 then 0x8000165e556164b9a1db5c9da851e798e5a else 0))) else (if j < 639 then (if j < 638 then (if j = 598 then 0x803ff8ea163ff0080dae6a53499179c1e47 else 0) else (if j = 638 then 0x800015d6b34f7398fd1c3c693ad57391e06 else 0)) else (if j < 658 then (if j = 639 then 0x80001532ac46f5794d383d290ae56b93e03 else 0) else (if j < 692 then (if j = 658 then 0x803ff58d016420d907b75a18c9753b97719 else 0) else (if j = 692 then 0x8000167a08b295c7ce473e655ab18b8566a else 0))))) else (if j < 745 then (if j < 703 then (if j < 702 then (if j = 695 then 0x8000177980ce9746ce463b666b757181a61 else 0) else (if j = 702 then 0x800017ad85cf55a626753926bb816a80271 else 0)) else (if j < 704 then (if j = 703 then 0x800018a112d05706a2723be5eb71718226a else 0) else (if j = 704 then 0x80001908eadfd625e67e38a73bc16680263 else 0))) else (if j < 748 then (if j < 746 then (if j = 745 then 0x80001b005ede56057aae3926cbb5658066c else 0) else (if j = 746 then 0x80042d1001d458549abf40a6cbb5677d65a else 0)) else (if j < 749 then (if j = 748 then 0x8004dce401cf9874eac642e6ab3d797f657 else 0) else (if j < 750 then (if j = 749 then 0x8007fef001af1a947abe4a660b017e7da54 else 0) else (if j = 750 then 0x800a5ffc427f1e14d6ab50e55a89937d24c else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 207 oHint uHint (207+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 207 oHint uHint (207+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 207 oHint uHint (207+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 207 oHint uHint (207+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 207 oHint uHint (207+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 207 oHint uHint (207+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 207 oHint uHint (207+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 207 oHint uHint (207+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 207 oHint uHint (207+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 207 oHint uHint (207+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 207 oHint uHint (207+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 207 oHint uHint (207+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 207 oHint uHint (207+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 207 oHint uHint (207+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 207 oHint uHint (207+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 207 oHint uHint (207+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 207 oHint uHint (207+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 207 oHint uHint (207+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 207 oHint uHint (207+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 207 oHint uHint (207+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 207 oHint uHint (207+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 207 oHint uHint (207+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 207 oHint uHint (207+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 207 oHint uHint (207+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 207 oHint uHint (207+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 207 oHint uHint (207+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 207 oHint uHint (207+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 207 oHint uHint (207+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 207 oHint uHint (207+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 207 oHint uHint (207+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 207 oHint uHint (207+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 207 oHint uHint (207+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 207 oHint uHint (207+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 207 oHint uHint (207+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 207 oHint uHint (207+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 207 oHint uHint (207+k)) 560 16 := by
  decide +kernel


theorem checked : Rows 207 208 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272))))) (append_segment (append_segment (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416)))) (append_segment (append_segment (append_segment pass432 pass448) (append_segment pass464 pass480)) (append_segment (append_segment pass496 pass512) (append_segment pass528 (append_segment pass544 pass560))))))

end Row207

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
