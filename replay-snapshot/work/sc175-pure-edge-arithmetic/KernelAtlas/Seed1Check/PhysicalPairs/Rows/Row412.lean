import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row412

private def oHint (j : Nat) : Nat := (if j < 664 then (if j < 660 then (if j < 454 then (if j = 453 then 0x3913a3c39e5fe90599ff1f2b3407ff8d98d else 0) else (if j < 659 then (if j = 454 then 0x314ff32fff59a2d6d9ee0bed332ffaa2d9d else 0) else (if j = 659 then 0xede44ee1db149b3eb8b2e4cb17bc87ffd64 else 0))) else (if j < 662 then (if j < 661 then (if j = 660 then 0xeca4ee9a15005e3ebcabe308b8885ff65b1 else 0) else (if j = 661 then 0xf4252ee9cf0e1adec0d9e948a86053ffd88 else 0)) else (if j < 663 then (if j = 662 then 0xf4a4bf15df1256df18d7f9cb074c88ffd2a else 0) else (if j = 663 then 0xf023af6db41e574e30f0e80b57bcc1ffd16 else 0)))) else (if j < 668 then (if j < 666 then (if j < 665 then (if j = 664 then 0xf7650f21f700994f4cd0f888f7f04fffd65 else 0) else (if j = 665 then 0xf5671ea6190f99dfc867fb49074465ffd6c else 0)) else (if j < 667 then (if j = 666 then 0xf4e62f7e0310573f00a0f4c8a7b0a6ffd2f else 0) else (if j = 667 then 0xf626ef1e2c00594f4c9efa0708246bf9173 else 0))) else (if j < 670 then (if j < 669 then (if j = 668 then 0xf2672ec211125d0f404de88738087bffd90 else 0) else (if j = 669 then 0xf525ff31b91cd73e54f7ef49b7f493ffd35 else 0)) else (if j < 671 then (if j = 670 then 0xf0a88ea1aa35521d1d6cffcbd76884f5529 else 0) else (if j = 671 then 0xfd66ee09a8221d8dd0fdf604189856ffd8c else 0)))))

private def uHint (j : Nat) : Nat := (if j < 543 then (if j < 471 then (if j < 438 then (if j < 433 then (if j < 431 then (if j = 428 then 0x800019b29c52e3e8555c98e004f5c2afde3 else 0) else (if j = 431 then 0x8000199a3d5da428e96d949f450ddab05df else 0)) else (if j < 436 then (if j = 433 then 0x80001a02654262f9a97d94df4519c0b6ddf else 0) else (if j < 437 then (if j = 436 then 0x800019fa01775f285999965f3551dba95e0 else 0) else (if j = 437 then 0x800019e6136e9e098978935f2529daaede3 else 0)))) else (if j < 448 then (if j < 439 then (if j = 438 then 0x80001ab981881d28eda0951eb559fba85cb else 0) else (if j = 439 then 0x800019f5dc6ddf78f9b9939eb57ddaacddb else 0)) else (if j < 457 then (if j = 448 then 0x800014e279c552e9c5a35723261ab48fdf3 else 0) else (if j < 468 then (if j = 457 then 0x8000152ab0b6d40829e45623d66ea18bdf7 else 0) else (if j = 468 then 0x800017962197e4d82147842289f6055fdc9 else 0))))) else (if j < 523 then (if j < 473 then (if j < 472 then (if j = 471 then 0x800016aa7d982198255a812439ca00635b9 else 0) else (if j = 472 then 0x8000175a209621e95d4282e399ce00615c4 else 0)) else (if j < 474 then (if j = 473 then 0x8000161a368d65892d7280a469aa19619ad else 0) else (if j < 475 then (if j = 474 then 0x800016c655a0e259151181a42a09fc601bb else 0) else (if j = 475 then 0x8000157e6792e35939727ee519ba0d63da6 else 0)))) else (if j < 528 then (if j < 524 then (if j = 523 then 0x800012d76e8c191b55456c5339ed04a4f21 else 0) else (if j < 527 then (if j = 524 then 0x8000125798a45aaa7cf465d3aa490fa2b1d else 0) else (if j = 527 then 0x800014170290da6ac55c6c5359d918a6709 else 0))) else (if j < 529 then (if j = 528 then 0x800014b6e9895aba557f6e13e9c91fa2704 else 0) else (if j < 530 then (if j = 529 then 0x8000143afb99df29b12b67150a19259fb02 else 0) else (if j = 530 then 0x8000138ed3981d89d5956bd4c9e51ea1efe else 0)))))) else (if j < 602 then (if j < 553 then (if j < 548 then (if j < 545 then (if j = 543 then 0x803718fcf8515ed777b266d4b818e291fff else 0) else (if j = 545 then 0x80371928d957df473fb26794e800e4917ff else 0)) else (if j < 550 then (if j = 548 then 0x80378aa0e4585b7673b9661547d0e393bff else 0) else (if j < 552 then (if j = 550 then 0x8037a920fb5f1bd75fa7695487b0e694fff else 0) else (if j = 552 then 0x80373aa0e7505b06b3cc635587f8e6927ff else 0)))) else (if j < 568 then (if j < 567 then (if j = 553 then 0x8037db64cd5c1726a3ca63d5c7a0ef937ff else 0) else (if j = 567 then 0x8035c66fff8cd72669287137b69e125f589 else 0)) else (if j < 574 then (if j = 568 then 0x80360627ff8b18b6692773f8568df95d59b else 0) else (if j < 599 then (if j = 574 then 0x8036b5d3ff8f5a25a5457079367e155e17c else 0) else (if j = 599 then 0x80001576dc8f178a5d786e5309c92aa4afd else 0))))) else (if j < 759 then (if j < 756 then (if j < 754 then (if j = 602 then 0x800014eed193d7f9c9ae6f5399c929a26fa else 0) else (if j = 754 then 0x80001706968f1677e60f8a2638619a59a5f else 0)) else (if j < 757 then (if j = 756 then 0x800017a68c8056478e438ba64805a659662 else 0) else (if j < 758 then (if j = 757 then 0x8000184a8e9294f69a228ce5e801b258a5a else 0) else (if j = 758 then 0x800019025a88d585c6788f6507a1be5a661 else 0)))) else (if j < 767 then (if j < 761 then (if j = 759 then 0x800018d2808554b6365e8ea667a5ca5724e else 0) else (if j < 766 then (if j = 761 then 0x800017e2a68f568791db8be6581dad59e51 else 0) else (if j = 766 then 0x800017166d7a9a89d9c58ae2e7460b6de12 else 0))) else (if j < 781 then (if j = 767 then 0x800017264c861fb96d7c8de2672a0b765f2 else 0) else (if j < 782 then (if j = 781 then 0x800017c641889c99159e8f2217720270e00 else 0) else (if j = 782 then 0x8000179e1b96a088b17090e1978200769e6 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 412 oHint uHint (412+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 412 oHint uHint (412+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 412 oHint uHint (412+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 412 oHint uHint (412+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 412 oHint uHint (412+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 412 oHint uHint (412+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 412 oHint uHint (412+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 412 oHint uHint (412+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 412 oHint uHint (412+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 412 oHint uHint (412+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 412 oHint uHint (412+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 412 oHint uHint (412+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 412 oHint uHint (412+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 412 oHint uHint (412+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 412 oHint uHint (412+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 412 oHint uHint (412+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 412 oHint uHint (412+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 412 oHint uHint (412+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 412 oHint uHint (412+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 412 oHint uHint (412+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 412 oHint uHint (412+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 412 oHint uHint (412+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 412 oHint uHint (412+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 412 oHint uHint (412+k)) 368 3 := by
  decide +kernel


theorem checked : Rows 412 413 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368)))))

end Row412

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
