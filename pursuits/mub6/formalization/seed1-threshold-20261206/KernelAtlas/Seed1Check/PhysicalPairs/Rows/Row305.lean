import KernelAtlas.Seed1Check.PhysicalPairs.ThresholdBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row305

private def oHint (j : Nat) : Nat := (if j < 474 then (if j < 466 then (if j < 387 then (if j < 385 then (if j < 384 then (if j = 308 then 0xcde8d007b19e865d4e190973999c87b7edb else 0) else (if j = 384 then 0x3cf4c4100f9e9cbfb6cb6208affd5a87686 else 0)) else (if j < 386 then (if j = 385 then 0x3cf3c48428a05abfaeaf5c880ffd7e86a84 else 0) else (if j = 386 then 0x36f2e3985a97dacffec868866fd56b87a88 else 0))) else (if j < 420 then (if j < 388 then (if j = 387 then 0x38723468519d9a0fd29c64471ffd778a66c else 0) else (if j = 388 then 0x3674a40c019b5d3fd6d76607dfe54e84e9f else 0)) else (if j < 421 then (if j = 420 then 0x6ef279b2de2d5a991a05b824944070567ff else 0) else (if j = 421 then 0x75f1993af82ed748c250a56644988d55fff else 0)))) else (if j < 470 then (if j < 468 then (if j < 467 then (if j = 466 then 0x37f0c40857a0d9ef8ab56647bffd947d271 else 0) else (if j = 467 then 0x34f2a4180d9fdc5f8ad763c7effd77782ac else 0)) else (if j < 469 then (if j = 468 then 0x3831d4940fa2dcaf32ba65497ffd6a7de81 else 0) else (if j = 469 then 0x35b0a49c41a0da3f6ea862c7affd927ce85 else 0))) else (if j < 472 then (if j < 471 then (if j = 470 then 0x303063886d98d94ffece69c51ffd9a7a295 else 0) else (if j = 471 then 0x30eea3c48c9b18cfeea46d855ffd9f7fa64 else 0)) else (if j < 473 then (if j = 472 then 0x3132b474129c1c5f92c864871ffd5f802ad else 0) else (if j = 473 then 0x3171e344339c5c7fcee26f074ffd5a7c296 else 0))))) else (if j < 661 then (if j < 653 then (if j < 476 then (if j < 475 then (if j = 474 then 0x30efb44c539d1b0f6eab6c072ffd6d8167b else 0) else (if j = 475 then 0x2ceef30c75991b1fb2da72c5affd717aa8f else 0)) else (if j < 582 then (if j = 476 then 0x306f23f046a11b6f0ad46ac79ffd7c73aa0 else 0) else (if j = 582 then 0x73072cc55b63457ffd84da5355e879e95d2 else 0))) else (if j < 659 then (if j < 657 then (if j = 653 then 0x7fc7bcc9736283fffd87ca9475f06efb5c0 else 0) else (if j = 657 then 0x8b0a9c5d8e6c84bffd55bb56e57479fa9ec else 0)) else (if j < 660 then (if j = 659 then 0x813c30ccc5999eeb1bf80bd92ffdc29ca07 else 0) else (if j = 660 then 0x7d3b30fce19c1d8a87ff14177f71a09665e else 0)))) else (if j < 665 then (if j < 663 then (if j < 662 then (if j = 661 then 0x7cbc109cd89b1eeac3ff13d95fad8c97245 else 0) else (if j = 662 then 0x807b01b4ca949dca9fff079a9ff1c796219 else 0)) else (if j < 664 then (if j = 663 then 0x84bd80dcc292208b63e804999ffdb3aa9f5 else 0) else (if j = 664 then 0x7eba21ccd7965cfa67ff0fd9bf6db392a49 else 0))) else (if j < 668 then (if j < 666 then (if j = 665 then 0x77f96168ef9f5c6a07ff12992ffdca89631 else 0) else (if j = 666 then 0x7bfb8100f59a1dea43ff0b17bff1cd99228 else 0)) else (if j < 669 then (if j = 668 then 0x763b003d07a41e5a4fec1816effdb192636 else 0) else (if j = 669 then 0x7b3cc074ed991feabbf00e99affd8f9ca28 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 542 then (if j < 366 then (if j < 345 then (if j < 342 then (if j < 340 then (if j = 338 then 0x803ff7464d6be1bb8128849528b85ba2790 else 0) else (if j < 341 then (if j = 340 then 0x803ff8cea65d9bfb5d0a851328c887a237d else 0) else (if j = 341 then 0x803ff6b5ed64651c396687d539443ba2383 else 0))) else (if j < 343 then (if j = 342 then 0x803ff8263a47e15c895587d3c9406c9bf83 else 0) else (if j < 344 then (if j = 343 then 0x803ff712835e9c5c41598e1388fc759b375 else 0) else (if j = 344 then 0x803ff8724953dfcbbd518054d8b88e96fa2 else 0)))) else (if j < 361 then (if j < 346 then (if j = 345 then 0x803ff756c55edcdc40fa895438887b9af93 else 0) else (if j < 360 then (if j = 346 then 0x803ff866604adb1c159888938900ac90380 else 0) else (if j = 360 then 0x8000165eb89852ba358e5a2669a8fdb89e5 else 0))) else (if j < 362 then (if j = 361 then 0x800017467e959209e1ba5725d9a109ba5ea else 0) else (if j < 363 then (if j = 362 then 0x8000164e789dd66a158b5ae579c8efbd5e5 else 0) else (if j = 363 then 0x8000151eaf9c16daa17a5d65f9b4eebc9da else 0))))) else (if j < 508 then (if j < 459 then (if j < 368 then (if j = 366 then 0x800016ae8c94147aa17f5ca549a4f5be9de else 0) else (if j < 422 then (if j = 368 then 0x800015e67d96559a3dc25a66099106bc1db else 0) else (if j = 422 then 0x803ff80dbf4ea43c11b0839549407895f88 else 0))) else (if j < 460 then (if j = 459 then 0x800016a6759b125991ed52272939259c261 else 0) else (if j < 463 then (if j = 460 then 0x800015fe5795d38a52085126f90d10a1274 else 0) else (if j = 463 then 0x800016be7a9c50390e2152a6e94d4095e5b else 0)))) else (if j < 538 then (if j < 536 then (if j = 508 then 0x800016c65190922a6e004ea6b9051ba1278 else 0) else (if j < 537 then (if j = 536 then 0x800015da78c21137e9fa939aca246681b14 else 0) else (if j = 537 then 0x803ffc5e2453d4b4e6f43229280d07e8dfc else 0))) else (if j < 540 then (if j < 539 then (if j = 538 then 0x803ffb09f4471ce4f72435e8d850ebee1eb else 0) else (if j = 539 then 0x803ffb79ba649c446af838a927f4ceeea0b else 0)) else (if j < 541 then (if j = 540 then 0x803ffbda1f5e5ac3fec936a767c4eff1e0c else 0) else (if j = 541 then 0x803ffa5982555f259b3b3ae99850d9eddde else 0)))))) else (if j < 632 then (if j < 559 then (if j < 556 then (if j < 554 then (if j = 542 then 0x803ff9ede959a26466f73927883cc0f420c else 0) else (if j < 555 then (if j = 554 then 0x803ffafa534698f582e7302838650ae91fb else 0) else (if j = 555 then 0x803ffb4e60591914e6a131a6d8050aece12 else 0))) else (if j < 557 then (if j = 556 then 0x803ff935fa4461c5af2235a878b8d0ed1f8 else 0) else (if j < 558 then (if j = 557 then 0x803ffaa615481c659af637e7081116f25d2 else 0) else (if j = 558 then 0x803ffa1a1a5d6044baba38263800e4f4a0b else 0)))) else (if j < 571 then (if j < 560 then (if j = 559 then 0x803ff8b9f04ca2e612fe3ae6b85cf0f35dc else 0) else (if j < 561 then (if j = 560 then 0x803ff95e56421e563ed832e6f8a105e9df6 else 0) else (if j = 561 then 0x803ffa51e9531b6616fc3568f864f8e89ee else 0))) else (if j < 630 then (if j < 573 then (if j = 571 then 0x803666898affe1e5a550639a4e1599719e9 else 0) else (if j = 573 then 0x803727457effe234c56160998e55a672de1 else 0)) else (if j < 631 then (if j = 630 then 0x800016a1ed5db1e5229152e4e5ab2d8b9a2 else 0) else (if j = 631 then 0x80001865db33b7a745f6502505b7308e997 else 0))))) else (if j < 760 then (if j < 754 then (if j < 752 then (if j = 632 then 0x80001432026dab77969d542555c74187989 else 0) else (if j < 753 then (if j = 752 then 0x80001512128ae50cc1014b1d595e0dcc56b else 0) else (if j = 753 then 0x80001562218c64ed54b646dd597207cfd70 else 0))) else (if j < 755 then (if j = 754 then 0x80001452408922bdb8f3491d996df6d296c else 0) else (if j < 756 then (if j = 755 then 0x800014fa3184e34d74f1485d496a00d3d64 else 0) else (if j = 756 then 0x80001482447ee2cd8d164b9dc949fad056c else 0)))) else (if j < 778 then (if j < 761 then (if j = 760 then 0x8000147a3e79249f14b5431c8965f5df964 else 0) else (if j < 762 then (if j = 761 then 0x8000157a4c8a627d84a746de4969f6ce57c else 0) else (if j = 762 then 0x8000148a527d610ed8d447dd395decdc95d else 0))) else (if j < 781 then (if j < 780 then (if j = 778 then 0x800017e930782145cb72591779fa0bb65c0 else 0) else (if j = 780 then 0x800017ad3e88e2c5373c5a975a1210b09c9 else 0)) else (if j < 782 then (if j = 781 then 0x800018a12d871ec62b195e57ba1a19aa1c3 else 0) else (if j = 782 then 0x800018813893a0659aed5f977a3a1ca51cd else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 305 oHint uHint (305+k)) 0 16 := by
  exact threshold_segment 305 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 305 oHint uHint (305+k)) 16 16 := by
  exact threshold_segment 305 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 305 oHint uHint (305+k)) 32 16 := by
  exact threshold_segment 305 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 305 oHint uHint (305+k)) 48 16 := by
  exact threshold_segment 305 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 305 oHint uHint (305+k)) 64 16 := by
  exact threshold_segment 305 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 305 oHint uHint (305+k)) 80 16 := by
  exact threshold_segment 305 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 305 oHint uHint (305+k)) 96 16 := by
  exact threshold_segment 305 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 305 oHint uHint (305+k)) 112 16 := by
  exact threshold_segment 305 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 305 oHint uHint (305+k)) 128 16 := by
  exact threshold_segment 305 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 305 oHint uHint (305+k)) 144 16 := by
  exact threshold_segment 305 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 305 oHint uHint (305+k)) 160 16 := by
  exact threshold_segment 305 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 305 oHint uHint (305+k)) 176 16 := by
  exact threshold_segment 305 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 305 oHint uHint (305+k)) 192 16 := by
  exact threshold_segment 305 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 305 oHint uHint (305+k)) 208 16 := by
  exact threshold_segment 305 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 305 oHint uHint (305+k)) 224 16 := by
  exact threshold_segment 305 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 305 oHint uHint (305+k)) 240 16 := by
  exact threshold_segment 305 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 305 oHint uHint (305+k)) 256 16 := by
  exact threshold_segment 305 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 305 oHint uHint (305+k)) 272 16 := by
  exact threshold_segment 305 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 305 oHint uHint (305+k)) 288 16 := by
  exact threshold_segment 305 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 305 oHint uHint (305+k)) 304 16 := by
  exact threshold_segment 305 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 305 oHint uHint (305+k)) 320 16 := by
  exact threshold_segment 305 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 305 oHint uHint (305+k)) 336 16 := by
  exact threshold_segment 305 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 305 oHint uHint (305+k)) 352 16 := by
  exact threshold_segment 305 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 305 oHint uHint (305+k)) 368 16 := by
  exact threshold_segment 305 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 305 oHint uHint (305+k)) 384 16 := by
  exact threshold_segment 305 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 305 oHint uHint (305+k)) 400 16 := by
  exact threshold_segment 305 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 305 oHint uHint (305+k)) 416 16 := by
  exact threshold_segment 305 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 305 oHint uHint (305+k)) 432 16 := by
  exact threshold_segment 305 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 305 oHint uHint (305+k)) 448 16 := by
  exact threshold_segment 305 oHint uHint 448 16 (by decide) (by decide) (by decide +kernel)


private theorem pass464 :
    segment (fun k => checkPair 305 oHint uHint (305+k)) 464 14 := by
  exact threshold_segment 305 oHint uHint 464 14 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 305 306 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224)))) (append_segment (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336))) (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 pass400)) (append_segment (append_segment pass416 pass432) (append_segment pass448 pass464)))))

end Row305

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
