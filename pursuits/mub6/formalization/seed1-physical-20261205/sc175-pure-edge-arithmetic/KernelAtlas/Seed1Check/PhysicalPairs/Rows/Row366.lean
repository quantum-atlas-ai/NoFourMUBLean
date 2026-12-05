import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row366

private def oHint (j : Nat) : Nat := (if j < 571 then (if j < 550 then (if j < 543 then (if j < 534 then (if j < 532 then (if j = 531 then 0x787f9448adf2bff3419d23196ef7e98440c else 0) else (if j < 533 then (if j = 532 then 0x783db55865f3fd8269f51edd9e4fe186801 else 0) else (if j = 533 then 0x747f74a449f6fef349e426da2ef7ee7f001 else 0))) else (if j < 535 then (if j = 534 then 0x73fd357475ebfc4355d821df0e37b88a001 else 0) else (if j < 536 then (if j = 535 then 0x6dbb468454e6fc3329da22616e37798fc01 else 0) else (if j = 536 then 0x75bf33f4f8fff943b58118d9ffa3f576830 else 0)))) else (if j < 546 then (if j < 544 then (if j = 543 then 0x757c462830f1f902c62e1d218d9fdb85801 else 0) else (if j < 545 then (if j = 544 then 0x76fd85284cf9bb9319f71d1cfe5fff79427 else 0) else (if j = 545 then 0x7479f70001eef8825e5425a1cd37b387014 else 0))) else (if j < 548 then (if j < 547 then (if j = 546 then 0x70bd660051f6bb52f1da13e13e6fd185001 else 0) else (if j = 547 then 0x7039d73437e5f932ae1b2263ad738290001 else 0)) else (if j < 549 then (if j = 548 then 0x6d3528c801d77403125e34a56c5f3a9082b else 0) else (if j = 549 then 0x6f39b73401ea7a42b62b29a0bdd3838801b else 0))))) else (if j < 564 then (if j < 553 then (if j < 551 then (if j = 550 then 0x6cfa370001e779a3721f2ba12dd7808940b else 0) else (if j < 552 then (if j = 551 then 0x67f8c7cc14e237139a0f2365dd835491801 else 0) else (if j = 552 then 0x6c77b81c01e1b453424e2666ecb36c90405 else 0))) else (if j < 562 then (if j = 553 then 0x67f2696801ccafe45e523ce6ac0efb9084c else 0) else (if j < 563 then (if j = 562 then 0xb8d34ffe383cc69b658cb30d44c9ecd9dc3 else 0) else (if j = 563 then 0xb7531ffdee3a494b81b1b70da485cbdf1cd else 0)))) else (if j < 567 then (if j < 565 then (if j = 564 then 0xba93bffe1430cb7b5d96b04ba51de9de5c6 else 0) else (if j < 566 then (if j = 565 then 0xb693affe1641cb0ac17fb00cd4eddddadda else 0) else (if j = 566 then 0xb7150ffdeb3d8b8acdaea88e14f1dfde5d4 else 0))) else (if j < 569 then (if j < 568 then (if j = 567 then 0xb514fffe4a4e05faa170a78e651e05d29cf else 0) else (if j = 568 then 0xb5956ffe114d4ada297da60e3509ecd7de4 else 0)) else (if j < 570 then (if j = 569 then 0xb5d51ffe134906fad59faacf04c9ead7dd5 else 0) else (if j = 570 then 0xbd532ffe12380c2b357bbc8a14adcdde5e7 else 0)))))) else (if j < 694 then (if j < 635 then (if j < 574 then (if j < 572 then (if j = 571 then 0xb6d3fffdf748095ac99eb30e7461c8db9e9 else 0) else (if j < 573 then (if j = 572 then 0xbed49ffe203e476b8d89b9caf495e7dc5d6 else 0) else (if j = 573 then 0xb853dffe3a4e084a9960b58cc499dfd61ea else 0))) else (if j < 633 then (if j = 574 then 0xbc14affe3c44ca5a7967ad0b650df9d91e0 else 0) else (if j < 634 then (if j = 633 then 0x2313373da09f09c623e4f99c6b500143a7d else 0) else (if j = 634 then 0x2391a7d5db8ec9b58beaf7dcdb14014b26f else 0)))) else (if j < 690 then (if j < 688 then (if j = 635 then 0x2fd03769ec86ccd5cfd2fc9b9a60014ba9d else 0) else (if j < 689 then (if j = 688 then 0x3f0fe865fe7a0cd6279fffd8a9c03c5328d else 0) else (if j = 689 then 0x2f91a821be95084677b7ffda0aa03148274 else 0))) else (if j < 692 then (if j < 691 then (if j = 690 then 0x3450c705a0a38846efc3ffd7ead82b44e9b else 0) else (if j = 691 then 0x270f4725c6a086e5fbf4fb5a3b6c0144691 else 0)) else (if j < 693 then (if j = 692 then 0x3a4fd7d999ac84873f9bffd6ea985d41694 else 0) else (if j = 693 then 0x4050183dc98d8ac6c789ffd859c4554ba94 else 0))))) else (if j < 700 then (if j < 697 then (if j < 695 then (if j = 694 then 0x4b4f1859d5818dd68787ffd689685553aa8 else 0) else (if j < 696 then (if j = 695 then 0x518fa8259e97ca776b6effd449748350aa6 else 0) else (if j = 696 then 0x39cde74dc29949b64bcbffd7aa801e496b1 else 0))) else (if j < 698 then (if j = 697 then 0x2e4ea80db79e474633c0ffda5aa4233f2a0 else 0) else (if j < 699 then (if j = 698 then 0x424e489206798c964f88ffd94960474dea5 else 0) else (if j = 699 then 0x440d97f1879ccbb683a4ffd759c83b48aca else 0)))) else (if j < 703 then (if j < 701 then (if j = 700 then 0x530f19719089cc76e365ffd5790889512a6 else 0) else (if j < 702 then (if j = 701 then 0x558e39c5717fd0c62781ffd558dc60556cb else 0) else (if j = 702 then 0x4c8cf83578a4c9469ba3ffd489d85a4bac7 else 0))) else (if j < 705 then (if j < 704 then (if j = 703 then 0x568eb8851eaccae76b7dffd2d960874bed0 else 0) else (if j = 704 then 0x5ecef9c93a964cc6e76dffd268e09f54ebc else 0)) else (if j < 745 then (if j = 705 then 0x55cdba1cf9a80ab69f85ffd3d92c894a6d0 else 0) else (if j = 745 then 0x668ebb306cac4d76bf88ffcff8b0af516ea else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 463 then (if j < 458 then (if j < 440 then (if j < 421 then (if j = 420 then 0x803c38d14f84aeb0077b47ef7563269d8f1 else 0) else (if j = 421 then 0x803e77d98b789d4333ff49323533229f4cc else 0)) else (if j < 449 then (if j = 440 then 0x803ff5549aa3ac681eba61ef5636e08dcd6 else 0) else (if j = 449 then 0x803ff70a4360e55c2518d3a035658c60a46 else 0))) else (if j < 460 then (if j < 459 then (if j = 458 then 0x803ff940fe7677f5b9f55df5f92cc4aad63 else 0) else (if j = 459 then 0x803ff7a16c8bf195361f65342970d5a7953 else 0)) else (if j < 461 then (if j = 460 then 0x803ff66d4d86b045ce8f63755984dba0959 else 0) else (if j < 462 then (if j = 461 then 0x803ff84d148cb1d53e4265365918cfa4558 else 0) else (if j = 462 then 0x803ff769387eb555b63c57b4c9e0dcac548 else 0))))) else (if j < 509 then (if j < 465 then (if j < 464 then (if j = 463 then 0x803ff73144972eb56e565af529ccf3a8135 else 0) else (if j = 464 then 0x803ff7792b73f5e5c2616135596cc6a4969 else 0)) else (if j < 508 then (if j = 465 then 0x803ff710fb8173a60a8857b639c0e3a554d else 0) else (if j = 508 then 0x803ff8011c82b0a66a4059765970e4a754e else 0))) else (if j < 640 then (if j < 639 then (if j = 509 then 0x803ff7e8cf6c359702765677396cd8a4165 else 0) else (if j = 639 then 0x800015f5a78221b9865a45310941a9ad12c else 0)) else (if j < 710 then (if j = 640 then 0x800016d57f8e59aa1a784370f9399caf138 else 0) else (if j < 719 then (if j = 710 then 0x8000150db3a219e6834332f349b1caa5d34 else 0) else (if j = 719 then 0x8007fffc818626139a27d5173841c761ddf else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 366 oHint uHint (366+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 366 oHint uHint (366+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 366 oHint uHint (366+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 366 oHint uHint (366+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 366 oHint uHint (366+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 366 oHint uHint (366+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 366 oHint uHint (366+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 366 oHint uHint (366+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 366 oHint uHint (366+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 366 oHint uHint (366+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 366 oHint uHint (366+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 366 oHint uHint (366+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 366 oHint uHint (366+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 366 oHint uHint (366+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 366 oHint uHint (366+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 366 oHint uHint (366+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 366 oHint uHint (366+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 366 oHint uHint (366+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 366 oHint uHint (366+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 366 oHint uHint (366+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 366 oHint uHint (366+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 366 oHint uHint (366+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 366 oHint uHint (366+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 366 oHint uHint (366+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 366 oHint uHint (366+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 366 oHint uHint (366+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 366 oHint uHint (366+k)) 416 1 := by
  decide +kernel


theorem checked : Rows 366 367 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)))) (append_segment (append_segment (append_segment pass208 (append_segment pass224 pass240)) (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304))) (append_segment (append_segment pass320 (append_segment pass336 pass352)) (append_segment (append_segment pass368 pass384) (append_segment pass400 pass416)))))

end Row366

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
