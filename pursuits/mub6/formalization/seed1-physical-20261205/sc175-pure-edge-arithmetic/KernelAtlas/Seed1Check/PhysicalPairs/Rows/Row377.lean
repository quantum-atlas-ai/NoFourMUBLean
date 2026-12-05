import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row377

private def oHint (j : Nat) : Nat := (if j < 573 then (if j < 551 then (if j < 543 then (if j < 534 then (if j < 532 then (if j = 531 then 0x7bfb73e8bfe83ff4fd6043174e938b7785e else 0) else (if j < 533 then (if j = 532 then 0x7a3bd4a05cf0fff40dab3c99de7ba37783a else 0) else (if j = 533 then 0x77fbf4385eeebff4cd9d4617deaf9771c4c else 0))) else (if j < 535 then (if j = 534 then 0x73bb54b45de9bff4f589409b5e63797e826 else 0) else (if j < 536 then (if j = 535 then 0x6d39a5a43be3fff4e18f405d1e774b82426 else 0) else (if j = 536 then 0x7d3eb338f2fe7d148d4a2d172fffbc6c05b else 0)))) else (if j < 546 then (if j < 544 then (if j = 543 then 0x757c655401f8bdd3fdde385cfe47b775c17 else 0) else (if j < 545 then (if j = 544 then 0x7afe14643bffff43e9b233191f17e068446 else 0) else (if j = 545 then 0x75f8965401ec7aa3d20d41dd7d7f7e7704f else 0))) else (if j < 549 then (if j < 547 then (if j = 546 then 0x727d051031f8bff44d8d2f9c6f0fac74026 else 0) else (if j = 547 then 0x6db8f67c01e53da445d5405f0de35683818 else 0)) else (if j < 550 then (if j = 549 then 0x7138066801e5fcb439ea44dccdfb5478855 else 0) else (if j = 550 then 0x6e37e64401e1fc44f5da499d6ddb447c842 else 0))))) else (if j < 566 then (if j < 563 then (if j < 552 then (if j = 551 then 0x6776372801da7a5549cc4560fd8f1785c35 else 0) else (if j < 562 then (if j = 552 then 0x6bb4879c01d7b654fe0b4aa1cca31f8444c else 0) else (if j = 562 then 0xb192cffe454787da3d8db08cf46dded8a00 else 0))) else (if j < 564 then (if j = 563 then 0xaf128ffdfc440a3a5db6b24e041dbfdfa00 else 0) else (if j < 565 then (if j = 564 then 0xb2530ffe1f3b8c6a25a0ac4c24add6de9ff else 0) else (if j = 565 then 0xadd2affe1c4a0bc99597ac0dd471c7dba0d else 0)))) else (if j < 569 then (if j < 567 then (if j = 566 then 0xae93affdef448c19c1caa4cf0471c7e0e05 else 0) else (if j < 568 then (if j = 567 then 0xad13effe4b54c709898aa58ef4a9ead2e06 else 0) else (if j = 568 then 0xac13affe0e520b5919a9a24fd479ced9a15 else 0))) else (if j < 571 then (if j < 570 then (if j = 569 then 0xad53fffe155007d9cdb6a74fc451d4d8a07 else 0) else (if j = 570 then 0xb3d27ffe21428d29e189b68b6431bddda1c else 0)) else (if j < 572 then (if j = 571 then 0xadd2effdfd4fca29a9b4ae8f83edb7dc618 else 0) else (if j = 572 then 0xb613dffe2e4748ca5192b50bd425d7dae10 else 0)))))) else (if j < 696 then (if j < 689 then (if j < 634 then (if j < 574 then (if j = 573 then 0xaf52dffe3f554949697ab18df41dcbd5a1e else 0) else (if j < 633 then (if j = 574 then 0xb3139ffe404ccb79497fa94c8491dcda616 else 0) else (if j = 633 then 0x271396c9a59ac66757f6ffd98b908327e6e else 0))) else (if j < 635 then (if j = 634 then 0x2712173de4890606efffff597b5c7e30663 else 0) else (if j < 688 then (if j = 635 then 0x34d0e6e1f88189f717d9ffd91a748435288 else 0) else (if j = 688 then 0x441087ba15744a5767a1ffd749a8b540e78 else 0)))) else (if j < 692 then (if j < 690 then (if j = 689 then 0x36d27799d28e8617abb6ffd84a90b533a61 else 0) else (if j < 691 then (if j = 690 then 0x3ad196b1b39cc647fbbeffd6dab0b12fe82 else 0) else (if j = 691 then 0x2d5036b1cc9ac4175ff5ffd77b7c8b2b67f else 0))) else (if j < 694 then (if j < 693 then (if j = 692 then 0x4010c781aaa5c2b83b98ffd65a7cd72da79 else 0) else (if j = 693 then 0x4510d7b5de890877d38bffd759b8ca38a7c else 0)) else (if j < 695 then (if j = 694 then 0x4e0f97b1ea7e4b27a78cffd5e954c83fe92 else 0) else (if j = 695 then 0x53d00799b79408085774ffd48950ee3c68f else 0))))) else (if j < 702 then (if j < 699 then (if j < 697 then (if j = 696 then 0x3fcf06d5ce94477793c3ffd63a6ca833e97 else 0) else (if j < 698 then (if j = 697 then 0x3710079dc69745677fb5ffd85a94ab2d282 else 0) else (if j = 698 then 0x46cf47fa14764a177f89ffd7d964be3ba8a else 0))) else (if j < 700 then (if j = 699 then 0x474e877d909ac94793a3ffd669d8b9326ad else 0) else (if j < 701 then (if j = 700 then 0x544f78c5a688c997df6effd5790cef3ce8d else 0) else (if j = 701 then 0x55ce88fd84800db73b8dffd528e8cb406b2 else 0)))) else (if j < 705 then (if j < 703 then (if j = 702 then 0x4ecdc7b583a206d7bba2ffd429d8d234aae else 0) else (if j < 704 then (if j = 703 then 0x564ef81535aa48383384ffd3b960ee356b2 else 0) else (if j = 704 then 0x5e4ef911509649a7df79ffd318dd023eaa6 else 0))) else (if j < 745 then (if j < 706 then (if j = 705 then 0x554e19750da847b7938cffd4494cf033eb4 else 0) else (if j = 706 then 0x640eabbcae90ccd6eb92ffd2886504416bf else 0)) else (if j < 747 then (if j = 745 then 0x63ce5a708aae0a178f95ffd188c5093a2cf else 0) else (if j = 747 then 0x70d16d3401a1d086d768eb5278053a4bac9 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 465 then (if j < 460 then (if j < 440 then (if j < 421 then (if j = 420 then 0x803ff8215779b5c18af957e965d34d88d23 else 0) else (if j = 421 then 0x803ff755936ee6b473595ceab5eb3488d10 else 0)) else (if j < 458 then (if j = 440 then 0x803ff57cde91afc8766862a937331576123 else 0) else (if j = 458 then 0x803ff87cf67a35e69dff54adcacd61831ab else 0))) else (if j < 462 then (if j < 461 then (if j = 460 then 0x803ff5bd45886eb6ba935d2d3b297775da0 else 0) else (if j = 461 then 0x803ff7910c8eb0462a4b5cae8abd6c7ad9c else 0)) else (if j < 464 then (if j = 462 then 0x803ff6a53281f336aa41512c1b8d7881d95 else 0) else (if j = 464 then 0x803ff6b5267773f6a66959ed2b0d627b5b0 else 0)))) else (if j < 682 then (if j < 509 then (if j < 508 then (if j = 465 then 0x803ff65cf68431b6fa8b526dbb717b7ad96 else 0) else (if j = 508 then 0x803ff74d14852ec75a4652edbb1d837bd9d else 0)) else (if j < 521 then (if j = 509 then 0x803ff730cf6ff367d27d512e8b1573799b0 else 0) else (if j = 521 then 0x8000154a406ee99b55487e19a68e889e1c5 else 0))) else (if j < 687 then (if j < 685 then (if j = 682 then 0x80001afceba067a599f8c316f84e3050202 else 0) else (if j = 685 then 0x80001d50699e67f4ca1ecc5668262b4ae0a else 0)) else (if j < 719 then (if j = 687 then 0x80001bd0baa226e5460fc5d728522a4ea00 else 0) else (if j = 719 then 0x8005bffc7a8626c3a223cf99381601541de else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 377 oHint uHint (377+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 377 oHint uHint (377+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 377 oHint uHint (377+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 377 oHint uHint (377+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 377 oHint uHint (377+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 377 oHint uHint (377+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 377 oHint uHint (377+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 377 oHint uHint (377+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 377 oHint uHint (377+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 377 oHint uHint (377+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 377 oHint uHint (377+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 377 oHint uHint (377+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 377 oHint uHint (377+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 377 oHint uHint (377+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 377 oHint uHint (377+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 377 oHint uHint (377+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 377 oHint uHint (377+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 377 oHint uHint (377+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 377 oHint uHint (377+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 377 oHint uHint (377+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 377 oHint uHint (377+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 377 oHint uHint (377+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 377 oHint uHint (377+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 377 oHint uHint (377+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 377 oHint uHint (377+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 377 oHint uHint (377+k)) 400 6 := by
  decide +kernel


theorem checked : Rows 377 378 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)))) (append_segment (append_segment (append_segment pass208 (append_segment pass224 pass240)) (append_segment pass256 (append_segment pass272 pass288))) (append_segment (append_segment pass304 (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 pass400)))))

end Row377

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
