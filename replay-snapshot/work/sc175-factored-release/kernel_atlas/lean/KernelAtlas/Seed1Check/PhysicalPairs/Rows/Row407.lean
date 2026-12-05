import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row407

private def oHint (j : Nat) : Nat := (if j < 662 then (if j < 454 then (if j < 451 then (if j < 450 then (if j = 442 then 0x3551524bba67240881ba16ec33b3ff99985 else 0) else (if j = 450 then 0x3691b38fba5b2706bdda0fac846fff9118f else 0)) else (if j < 453 then (if j = 451 then 0x3acfe2bfbb6066f7adbc1369f423ff971a8 else 0) else (if j = 453 then 0x3a8ff36f9d58aa166ded126a94afff889b9 else 0))) else (if j < 659 then (if j < 455 then (if j = 454 then 0x360c730bf0526477bdd0006c3403f49ddc5 else 0) else (if j = 455 then 0x3dcbd2c3ff57a4785d9503a9c413eba75c2 else 0)) else (if j < 660 then (if j = 659 then 0xfba7bfe2040614df2cccfeca56e8e9ffcd7 else 0) else (if j < 661 then (if j = 660 then 0xeea78eee3000584e9ce3f309b7d0e2e893e else 0) else (if j = 661 then 0xfbe87f79f20694cec910ffc8f78cc3f7d08 else 0))))) else (if j < 667 then (if j < 664 then (if j < 663 then (if j = 662 then 0xee675ede121611fe5924ffce46951beb0c4 else 0) else (if j = 663 then 0xf6e6affddf17916e1920f9cc36fd34f8c94 else 0)) else (if j < 665 then (if j = 664 then 0xf1676eee1e07542e991cffcbc730edea0fc else 0) else (if j < 666 then (if j = 665 then 0xeba9ae4e4914d4eed8c7ffcd168503e7106 else 0) else (if j = 666 then 0xf2e8df923011516e90e6ffcb26f133ee4bd else 0)))) else (if j < 669 then (if j < 668 then (if j = 667 then 0xed691ece4b0953de90f7ffca875907e150f else 0) else (if j = 668 then 0xf96adf623b09167f687fffc78728e6f8513 else 0)) else (if j < 670 then (if j = 669 then 0xf7692f6de71951adf53bffcb67210bf38be else 0) else (if j < 671 then (if j = 670 then 0xe3ea3e19d13a4e3c8db7ffcf869904dfcef else 0) else (if j = 671 then 0xf3a9adc9c424970d955fffc7f794ceead3b else 0))))))

private def uHint (j : Nat) : Nat := (if j < 476 then (if j < 457 then (if j < 438 then (if j < 433 then (if j < 431 then (if j = 428 then 0x80001a165d5f6318296291a2a56a9a9394a else 0) else (if j = 431 then 0x80001a09fc69e388b9718de1f57eae94947 else 0)) else (if j < 436 then (if j = 433 then 0x80001a5e264fa26979808e21d582989b146 else 0) else (if j < 437 then (if j = 436 then 0x80001a49c6859e4811a18ee205ceae8c54a else 0) else (if j = 437 then 0x80001a31d77cdd193d848be1d5b2ad9154f else 0)))) else (if j < 447 then (if j < 439 then (if j = 438 then 0x80001af948965c8895a88d6185dec98b53a else 0) else (if j < 444 then (if j = 439 then 0x80001a41a27d1ea8adbf8ca165eea890d49 else 0) else (if j = 444 then 0x8000154a98bd5558ada44b25d6bf04821b5 else 0))) else (if j < 448 then (if j = 447 then 0x800015829faf175885b24da586c6f1849b5 else 0) else (if j < 456 then (if j = 448 then 0x8000146e7fcd1209b1ad4865b6bb12829b3 else 0) else (if j = 456 then 0x8000159a94bd1068d5db4865e6e2f9829bd else 0))))) else (if j < 470 then (if j < 467 then (if j < 466 then (if j = 457 then 0x800014babdbe1327fdee476656fb037edb6 else 0) else (if j = 466 then 0x80001736558fe5f7297880266a1e654fd6d else 0)) else (if j < 468 then (if j = 467 then 0x8000172a1b8b6528618880266a02665156d else 0) else (if j < 469 then (if j = 468 then 0x8000174e1f98a698393981664a5e5f4c16f else 0) else (if j = 469 then 0x8000179e4798e287c95981e5ea3a505097a else 0)))) else (if j < 473 then (if j < 471 then (if j = 470 then 0x800016826288a2e85d9c7da7a9e26453d60 else 0) else (if j < 472 then (if j = 471 then 0x8000164a7f97a34839527d682a265b5115d else 0) else (if j = 472 then 0x800017161d966399793480275a2e584e16c else 0))) else (if j < 474 then (if j = 473 then 0x800015b6398d27494d677d285a12764e54e else 0) else (if j < 475 then (if j = 474 then 0x8000167a53a1242929057ee7ea66544d561 else 0) else (if j = 475 then 0x800015126b922529516b7b290a1e6a51946 else 0)))))) else (if j < 754 then (if j < 566 then (if j < 523 then (if j < 520 then (if j = 476 then 0x8000167a3e94a3887d807e66ea265854961 else 0) else (if j = 520 then 0x8000d1b7ff98154be8e968962a35a68aeae else 0)) else (if j < 524 then (if j = 523 then 0x800013674a901a6ac9446a96ca09a28b6a8 else 0) else (if j < 565 then (if j = 524 then 0x800012eb74a5dbba10f864971a69a9896a8 else 0) else (if j = 565 then 0x80369653ff8359063d416cfab6c26454139 else 0)))) else (if j < 569 then (if j < 567 then (if j = 566 then 0x803605b7ff789747197970fa36ba6351d3e else 0) else (if j < 568 then (if j = 567 then 0x8035c6a7ff85d5769d456db886ce7757537 else 0) else (if j = 568 then 0x80361663ff8417169144703946be5c5514a else 0))) else (if j < 573 then (if j = 569 then 0x8035f633ff8514e6b1686e39b6be725313d else 0) else (if j < 574 then (if j = 573 then 0x8037766fff95d8e51d3b693b36a66e54d3a else 0) else (if j = 574 then 0x8036b613ff87d885e1606d39d6aa6958536 else 0))))) else (if j < 761 then (if j < 757 then (if j < 756 then (if j = 754 then 0x8000172e9d8f9568120287a82871e54b632 else 0) else (if j = 756 then 0x800017c691805567c63788a8281df14ba34 else 0)) else (if j < 758 then (if j = 757 then 0x8000186a959413d6ce108967e829fa49a2f else 0) else (if j < 759 then (if j = 758 then 0x8000191a5f8a14b5fe678b66c7d2034ce38 else 0) else (if j = 759 then 0x800018ea868693c66e4e8b67f7c9f74c635 else 0)))) else (if j < 767 then (if j < 762 then (if j = 761 then 0x8000180aad905567bdcd89287839f74aa23 else 0) else (if j < 766 then (if j = 762 then 0x8000176ab288d2d89a008928b869d84aa33 else 0) else (if j = 766 then 0x800016f24d7c9b49e9d681a4e7b687621ab else 0))) else (if j < 781 then (if j = 767 then 0x800016f62b882099818d842457968a6b988 else 0) else (if j < 782 then (if j = 781 then 0x8000179e1f8a9d592dae862407de7e65198 else 0) else (if j = 782 then 0x80001769f798a168d58087a397ea7e6bd7b else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 407 oHint uHint (407+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 407 oHint uHint (407+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 407 oHint uHint (407+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 407 oHint uHint (407+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 407 oHint uHint (407+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 407 oHint uHint (407+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 407 oHint uHint (407+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 407 oHint uHint (407+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 407 oHint uHint (407+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 407 oHint uHint (407+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 407 oHint uHint (407+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 407 oHint uHint (407+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 407 oHint uHint (407+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 407 oHint uHint (407+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 407 oHint uHint (407+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 407 oHint uHint (407+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 407 oHint uHint (407+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 407 oHint uHint (407+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 407 oHint uHint (407+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 407 oHint uHint (407+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 407 oHint uHint (407+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 407 oHint uHint (407+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 407 oHint uHint (407+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 407 oHint uHint (407+k)) 368 8 := by
  decide +kernel


theorem checked : Rows 407 408 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368)))))

end Row407

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
