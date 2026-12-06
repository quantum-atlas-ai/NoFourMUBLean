import KernelAtlas.Seed1Check.PhysicalPairs.ThresholdBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row297

private def oHint (j : Nat) : Nat := (if j < 473 then (if j < 466 then (if j < 385 then (if j < 329 then (if j = 315 then 0xa92ec6abd245691774f450eb96005f88fff else 0) else (if j < 384 then (if j = 329 then 0x97b157c777435c26c60b672b355c92727ff else 0) else (if j = 384 then 0x3cb753d80193e3bdcb19598baffd57776bb else 0))) else (if j < 387 then (if j < 386 then (if j = 385 then 0x3d3754141894e35d9703518afffd6876ad7 else 0) else (if j = 386 then 0x34f69308488be1ee332d5e88fffd52776d8 else 0)) else (if j < 388 then (if j = 387 then 0x387673d84590e1dd9f0c5aca5ffd5078ecd else 0) else (if j = 388 then 0x363753bc018ee48db32e5ccb9fd14b726da else 0)))) else (if j < 469 then (if j < 467 then (if j = 466 then 0x38b403844a96e16d9b0d5bca9ffd796febd else 0) else (if j < 468 then (if j = 467 then 0x3475e3800896645d672e574b2ffd6768af7 else 0) else (if j = 468 then 0x37b5641c069923fceb225b0ceffd506d2d0 else 0))) else (if j < 471 then (if j < 470 then (if j = 469 then 0x357553c03a96a2ed0b1b560afffd626baf8 else 0) else (if j = 470 then 0x2ff442a4698e215dfb345cc82ffd726bafa else 0)) else (if j < 472 then (if j = 471 then 0x30f302d8878fa01dd32263088ffd6770ad1 else 0) else (if j = 472 then 0x2fb793941290248d1f47588b2ffd366ab1d else 0))))) else (if j < 661 then (if j < 476 then (if j < 474 then (if j = 473 then 0x30b4b2cc3092a2bdd744650a9ffd4b6cad5 else 0) else (if j < 475 then (if j = 474 then 0x2fb503405291e23cff44624b0ffd2c6d6f5 else 0) else (if j = 475 then 0x2bb30208768f218da35d68091ffd3f6aaf5 else 0))) else (if j < 659 then (if j < 587 then (if j = 476 then 0x2eb372ec4399a29cdb4c5dcaeffd4b6430f else 0) else (if j = 587 then 0x98d53a862a6824cd140199179690c9e4622 else 0)) else (if j < 660 then (if j = 659 then 0x89fca0d4ac94240d1f512256dffd47c3db1 else 0) else (if j = 660 then 0x823d2054cd96e2cc578b21953ffd47b6605 else 0)))) else (if j < 665 then (if j < 663 then (if j < 662 then (if j = 661 then 0x82bd6040c794e38cd37225977ffd28b81e9 else 0) else (if j = 662 then 0x8cbc61a89b8de32d23531e987ffd44c1db2 else 0)) else (if j < 664 then (if j = 663 then 0x927f30f4898ba5fe2b2c1f56effd11dc990 else 0) else (if j = 664 then 0x86bc913cb19061fc97841d976ffd48b79ec else 0))) else (if j < 668 then (if j < 666 then (if j = 665 then 0x80fa2150dc9961dc035926d79ffd6dac5cc else 0) else (if j = 666 then 0x86bd00e0d493641c7b5221d57ffd57c29bf else 0)) else (if j < 669 then (if j = 668 then 0x7cfb9018ff9e63ac134e2b952ffd54b31de else 0) else (if j = 669 then 0x85fe3070ce9124dd573927d7dffd10c55bf else 0))))))

private def uHint (j : Nat) : Nat := (if j < 567 then (if j < 538 then (if j < 368 then (if j < 362 then (if j < 361 then (if j = 360 then 0x800015d2d098d2ba89886e281a2da79513a else 0) else (if j = 361 then 0x800016be9496124a21b76b675a19ad97549 else 0)) else (if j < 363 then (if j = 362 then 0x800015d68f9dd64a4d8b6f673a399998942 else 0) else (if j < 366 then (if j = 363 then 0x800014b2c59c166ae57b71e7ea399c9752e else 0) else (if j = 366 then 0x8000161ea994545add7e70a72a25a099d37 else 0)))) else (if j < 460 then (if j < 459 then (if j = 368 then 0x800015729396557a79c06ea79a11a99813b else 0) else (if j = 459 then 0x800016da7ea093d839fe68275a461a6cd86 else 0)) else (if j < 463 then (if j = 460 then 0x80001622629e5419161567276a26096fd97 else 0) else (if j < 537 then (if j = 463 then 0x800016d682a31157c23667270a6a2f68184 else 0) else (if j = 537 then 0x803ffbf61350d2559f2353ec38d5e0af11f else 0))))) else (if j < 554 then (if j < 540 then (if j < 539 then (if j = 538 then 0x803ffa99e443dae5b74e58ebc90dbeb4513 else 0) else (if j = 539 then 0x803ffb09a7605a053f285cac68a9b1b2128 else 0)) else (if j < 541 then (if j = 540 then 0x803ffb7e09599864d6f9596a8881cbb752c else 0) else (if j < 542 then (if j = 541 then 0x803ff9dd7552dd365b615eec8905afb2906 else 0) else (if j = 542 then 0x803ff979d454a0454b265d6a98e99cb852e else 0)))) else (if j < 559 then (if j < 556 then (if j = 554 then 0x803ffa8a424356c63b15526b092ddeb0520 else 0) else (if j < 557 then (if j = 556 then 0x803ff8b1eb411fc6734d59ab5971a5b291e else 0) else (if j = 557 then 0x803ffa460144da76631d5aa9a8d9e1ba0ff else 0))) else (if j < 563 then (if j = 559 then 0x803ff84ddd4920f6e3255ee95915bcba10a else 0) else (if j < 565 then (if j = 563 then 0x8037975960ffddf5f1746ddc0ee2455652e else 0) else (if j = 565 then 0x8037570198ffdf95994e6b9b4ede4057d42 else 0)))))) else (if j < 752 then (if j < 572 then (if j < 569 then (if j < 568 then (if j = 567 then 0x803a07b19dffdb756d6c67d9ffca814e912 else 0) else (if j = 568 then 0x8037f625cdffdf5615356adafefa4f53147 else 0)) else (if j < 570 then (if j = 569 then 0x8038f6e990ffdc9611706b9b1f4e684f923 else 0) else (if j < 571 then (if j = 570 then 0x803667298effe084b9776f1b7e76245cd54 else 0) else (if j = 571 then 0x803786bd85ffdfe5d15f6d5bae9a3e58548 else 0)))) else (if j < 630 then (if j < 573 then (if j = 572 then 0x8038375974ffdd84f1a76e9b0f065254d2c else 0) else (if j = 573 then 0x803857957affdff4e56f6adabeee5058939 else 0)) else (if j < 631 then (if j = 630 then 0x800016d9e961b035ba6d59e28682fe8c1a2 else 0) else (if j < 632 then (if j = 631 then 0x8000187dd8393617e1d05822a693058e991 else 0) else (if j = 632 then 0x80001471fc70ea483a725922e69b0e8a98f else 0))))) else (if j < 761 then (if j < 754 then (if j < 753 then (if j = 752 then 0x80001536088d64fc0528625df98e6aaad21 else 0) else (if j = 753 then 0x80001586158fa4cc8cdf5f5de99666ac928 else 0)) else (if j < 755 then (if j = 754 then 0x80001482358ca2dcd918625e59925cad11f else 0) else (if j < 760 then (if j = 755 then 0x8000152e2087230ccd1860dd99965eb151c else 0) else (if j = 760 then 0x800014ae2d7ce46e40e25ddcd98259b9120 else 0)))) else (if j < 780 then (if j < 762 then (if j = 761 then 0x800015a2438e627c9cd0601f198a5ea8d2e else 0) else (if j < 778 then (if j = 762 then 0x800014ca4280e0de00ff5ddd293620bed52 else 0) else (if j = 778 then 0x800017e93b7b605607576e97aa567599158 else 0))) else (if j < 781 then (if j = 780 then 0x800017b1498ba1d573236f179a6e7b93d60 else 0) else (if j < 782 then (if j = 781 then 0x800018a935899dc657087117aa8e7f9055b else 0) else (if j = 782 then 0x800018894195df65c6dc71979aaa838bd63 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 297 oHint uHint (297+k)) 0 16 := by
  exact threshold_segment 297 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 297 oHint uHint (297+k)) 16 16 := by
  exact threshold_segment 297 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 297 oHint uHint (297+k)) 32 16 := by
  exact threshold_segment 297 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 297 oHint uHint (297+k)) 48 16 := by
  exact threshold_segment 297 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 297 oHint uHint (297+k)) 64 16 := by
  exact threshold_segment 297 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 297 oHint uHint (297+k)) 80 16 := by
  exact threshold_segment 297 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 297 oHint uHint (297+k)) 96 16 := by
  exact threshold_segment 297 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 297 oHint uHint (297+k)) 112 16 := by
  exact threshold_segment 297 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 297 oHint uHint (297+k)) 128 16 := by
  exact threshold_segment 297 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 297 oHint uHint (297+k)) 144 16 := by
  exact threshold_segment 297 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 297 oHint uHint (297+k)) 160 16 := by
  exact threshold_segment 297 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 297 oHint uHint (297+k)) 176 16 := by
  exact threshold_segment 297 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 297 oHint uHint (297+k)) 192 16 := by
  exact threshold_segment 297 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 297 oHint uHint (297+k)) 208 16 := by
  exact threshold_segment 297 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 297 oHint uHint (297+k)) 224 16 := by
  exact threshold_segment 297 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 297 oHint uHint (297+k)) 240 16 := by
  exact threshold_segment 297 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 297 oHint uHint (297+k)) 256 16 := by
  exact threshold_segment 297 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 297 oHint uHint (297+k)) 272 16 := by
  exact threshold_segment 297 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 297 oHint uHint (297+k)) 288 16 := by
  exact threshold_segment 297 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 297 oHint uHint (297+k)) 304 16 := by
  exact threshold_segment 297 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 297 oHint uHint (297+k)) 320 16 := by
  exact threshold_segment 297 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 297 oHint uHint (297+k)) 336 16 := by
  exact threshold_segment 297 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 297 oHint uHint (297+k)) 352 16 := by
  exact threshold_segment 297 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 297 oHint uHint (297+k)) 368 16 := by
  exact threshold_segment 297 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 297 oHint uHint (297+k)) 384 16 := by
  exact threshold_segment 297 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 297 oHint uHint (297+k)) 400 16 := by
  exact threshold_segment 297 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 297 oHint uHint (297+k)) 416 16 := by
  exact threshold_segment 297 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 297 oHint uHint (297+k)) 432 16 := by
  exact threshold_segment 297 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 297 oHint uHint (297+k)) 448 16 := by
  exact threshold_segment 297 oHint uHint 448 16 (by decide) (by decide) (by decide +kernel)


private theorem pass464 :
    segment (fun k => checkPair 297 oHint uHint (297+k)) 464 16 := by
  exact threshold_segment 297 oHint uHint 464 16 (by decide) (by decide) (by decide +kernel)


private theorem pass480 :
    segment (fun k => checkPair 297 oHint uHint (297+k)) 480 6 := by
  exact threshold_segment 297 oHint uHint 480 6 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 297 298 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224)))) (append_segment (append_segment (append_segment (append_segment pass240 pass256) (append_segment pass272 pass288)) (append_segment (append_segment pass304 pass320) (append_segment pass336 pass352))) (append_segment (append_segment (append_segment pass368 pass384) (append_segment pass400 pass416)) (append_segment (append_segment pass432 pass448) (append_segment pass464 pass480)))))

end Row297

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
