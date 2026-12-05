import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row016

private def oHint (j : Nat) : Nat := (if j < 477 then (if j < 224 then (if j < 219 then (if j < 217 then (if j < 216 then (if j = 215 then 0x476bf377ff835ae336935d2793899c7f392 else 0) else (if j = 216 then 0x47ebd2b7ff7a5dd37ea85fa5c3c18380fa9 else 0)) else (if j < 218 then (if j = 217 then 0x446c326bff741da3aecc5b27a381877f3af else 0) else (if j = 218 then 0x47aaa36fff75dd932aa55a2673d9977ff9f else 0))) else (if j < 221 then (if j < 220 then (if j = 219 then 0x4a2a2443ff851ae2ba78606593d59e8437f else 0) else (if j = 220 then 0x466ae40bff8ada42329a5ae86399a08277b else 0)) else (if j < 222 then (if j = 221 then 0x446b527bff7dddb2ead05fe763b9708379a else 0) else (if j < 223 then (if j = 222 then 0x3fabf20fff765df31efa5a6993696f817a7 else 0) else (if j = 223 then 0x402ca28fff759d436ed255ea837d89777b4 else 0))))) else (if j < 398 then (if j < 226 then (if j < 225 then (if j = 224 then 0x44ab834bff789c5376a25b27e3b98e7a7aa else 0) else (if j = 225 then 0x406bb1e7ff6be0438eec5927d3b56a7e3c6 else 0)) else (if j < 227 then (if j = 226 then 0x426c132bff82dba2cab75969f3a1897bb96 else 0) else (if j < 228 then (if j = 227 then 0x466aa45bff87d942ae825ce7f3cd9d7fb7b else 0) else (if j = 228 then 0x43ea432bff7a9dc27ecb592823cd8781795 else 0)))) else (if j < 400 then (if j < 399 then (if j = 398 then 0x6d7d1ef14c365cef388bf40a965801eea33 else 0) else (if j = 399 then 0x6fbb0f0d9c21610e4c82ea8a678401e6e30 else 0)) else (if j < 401 then (if j = 400 then 0x6837fe51bb18a36e08a1dc0f979c01d9247 else 0) else (if j < 402 then (if j = 401 then 0x67f92f45c10f24adec77e0cc87c801e562a else 0) else (if j = 402 then 0x683bbed553359f2e749ae74ac6f001f0a34 else 0)))))) else (if j < 486 then (if j < 481 then (if j < 479 then (if j < 478 then (if j = 477 then 0x693dafb94f211e7f8880fc8b25ec01f460c else 0) else (if j = 478 then 0x683b6ef56e1ee05ec0aeee8d669c01e8623 else 0)) else (if j < 480 then (if j = 479 then 0x647d3f812b3a9e1f0871f08956180affe17 else 0) else (if j = 480 then 0x62ba4ef56028226ee470e4cdc68801ed234 else 0))) else (if j < 483 then (if j < 482 then (if j = 481 then 0x62fe5f3116305bffb8b8fd0ce53801f7210 else 0) else (if j = 482 then 0x5bfc0f5d1d205fbf9cb6f4cfe54001f320d else 0)) else (if j < 484 then (if j = 483 then 0x61ba4f6d8113a30e14aae5ccd72001ef214 else 0) else (if j < 485 then (if j = 484 then 0x5dbc7ffd30211fbf1c96f30c05dc07fddfb else 0) else (if j = 485 then 0x5c3c7efd0c361f7f1ca9eccd45a801fbe1c else 0))))) else (if j < 768 then (if j < 712 then (if j < 711 then (if j = 486 then 0x5dbdcf850035dadf7cc5fb8cb4dc1fffdee else 0) else (if j = 711 then 0xacf99af6015afff17963bc3c37ce73090d4 else 0)) else (if j < 762 then (if j = 712 then 0xb4b95b25fd54fff23144c4b818b64d074e7 else 0) else (if j < 763 then (if j = 762 then 0xb51bc62204de2963219e6317effdce34266 else 0) else (if j = 763 then 0x9f3928ba386cbe923560a3fff6fa9d0a8fb else 0)))) else (if j < 771 then (if j < 769 then (if j = 768 then 0xa4f968ce3369bff2953daabe17be8003906 else 0) else (if j = 769 then 0x9e786a4a1e5abe41499aaefff6e67f120d5 else 0)) else (if j < 772 then (if j = 771 then 0xa9fb6a7a225f3ff1b543b5fce89260038d9 else 0) else (if j < 775 then (if j = 772 then 0x9af9183a4a70bd12a15e9cbff78a940acf9 else 0) else (if j = 775 then 0xa4fbea7a2766bff0c55bb33f27be78078cd else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 513 then (if j < 340 then (if j < 285 then (if j < 79 then (if j < 32 then (if j < 31 then (if j = 26 then 0x80001a199357af54aa74a1d4db711a71682 else 0) else (if j = 31 then 0x800019d1cc512f642e869fd47b792b6de8a else 0)) else (if j < 51 then (if j = 32 then 0x80001aada25672b32271a2934bb91e71a83 else 0) else (if j = 51 then 0x803756a5a5f00e5ac94992cfdffd1d699f1 else 0))) else (if j < 81 then (if j < 80 then (if j = 79 then 0x80001859cd74a3282e107721c775e68ae18 else 0) else (if j = 80 then 0x800016e5b77465086a57751f6781f58ce2d else 0)) else (if j < 281 then (if j = 81 then 0x8000185a15606017fa587e2216f5d78d21c else 0) else (if j < 282 then (if j = 281 then 0x803ff6795589f64c60675c17bb0ccfc4a75 else 0) else (if j = 282 then 0x803ff4b5ab852f9d1ccf62d37c7073cce87 else 0))))) else (if j < 332 then (if j < 303 then (if j < 301 then (if j = 285 then 0x803ff52d9f96f33cf04a6450fc6869d7689 else 0) else (if j = 301 then 0x803ff329f27b492d17815ff3c7561b95d05 else 0)) else (if j < 311 then (if j = 303 then 0x803ff4f60b60876d177b5c32079a1b9a10b else 0) else (if j = 311 then 0x803c56c21c73a79fac015bd80a7d13baa7d else 0))) else (if j < 337 then (if j < 334 then (if j = 332 then 0x803ff569f874440d77425932477e3392d20 else 0) else (if j = 334 then 0x803ff3cdc37d088d4f7e60b147da298ed17 else 0)) else (if j < 338 then (if j = 337 then 0x803ff47a0589428cfb535c72c6fe678e10c else 0) else (if j < 339 then (if j = 338 then 0x80001925a17fe48755f887156941949066a else 0) else (if j = 339 then 0x800019c1ac772346e61b86d679518a8c671 else 0)))))) else (if j < 368 then (if j < 344 then (if j < 342 then (if j < 341 then (if j = 340 then 0x800019a1db7361e72e0581d689818b8ce74 else 0) else (if j = 341 then 0x8000185da772e6976e328056e8d9aa8ee79 else 0)) else (if j < 343 then (if j = 342 then 0x800018d1cc61e447ce3f7a582901a58de7b else 0) else (if j = 343 then 0x80001855f269a297aa3d799829019d8d687 else 0))) else (if j < 364 then (if j < 346 then (if j = 344 then 0x80001a01857621b7de0f86d6694d8b90661 else 0) else (if j = 346 then 0x80001971c563a017f2507c190905928ce7c else 0)) else (if j < 365 then (if j = 364 then 0x8000196214692395da4265e2a65e3a7be7d else 0) else (if j < 367 then (if j = 365 then 0x800018824b5ae466265c60a2b67a337de8b else 0) else (if j = 367 then 0x8000197e2c582416364860e27682407d67f else 0))))) else (if j < 377 then (if j < 370 then (if j < 369 then (if j = 368 then 0x8000177e4257e327b260602186f2168328b else 0) else (if j = 369 then 0x8000190a1e52e336ae78612176a62e7f691 else 0)) else (if j < 376 then (if j = 370 then 0x80001935ed64a545ea69672196623c7c287 else 0) else (if j = 376 then 0x80001816415ca7067e3b6062d676447e679 else 0))) else (if j < 422 then (if j < 420 then (if j = 377 then 0x800019322c5be705465a61e2c62a547b682 else 0) else (if j = 420 then 0x80001975a8aea0b541eba96138862d66d5e else 0)) else (if j < 511 then (if j = 422 then 0x80001965746c2487ca498297f8c1a68ee68 else 0) else (if j < 512 then (if j = 511 then 0x803e1d61f05f71983419ffdaf4f54c859b0 else 0) else (if j = 512 then 0x8033fa0e336c2b4b9801d05ad6158a8a5db else 0))))))) else (if j < 583 then (if j < 533 then (if j < 517 then (if j < 515 then (if j < 514 then (if j = 513 then 0x803d2ee59756e9652578ffde34d15a7dd94 else 0) else (if j = 514 then 0x803d2fbd78602302f230ffe0646d657ad89 else 0)) else (if j < 516 then (if j = 515 then 0x803edf4d80586d63ad8cffdfa4a54f7cd95 else 0) else (if j = 516 then 0x803f1dc1c74bb4874885ffdd14ed468299f else 0))) else (if j < 519 then (if j < 518 then (if j = 517 then 0x803faead825f3415cca8ffde34b146801a5 else 0) else (if j = 518 then 0x803ced15e269b5378801f39c64f953869bd else 0)) else (if j < 531 then (if j = 519 then 0x803e9ffd565ba5c25a4dfe61f46d5b78589 else 0) else (if j < 532 then (if j = 531 then 0x8000181e868c17e6123ea09e69910d66690 else 0) else (if j = 532 then 0x800018a64b901945266ba11e79d4f663e9c else 0))))) else (if j < 577 then (if j < 551 then (if j < 546 then (if j = 533 then 0x800017d6558ed856565c9cde99b51463698 else 0) else (if j = 546 then 0x80001916598dd7d58a4aa31da9d90064293 else 0)) else (if j < 575 then (if j = 551 then 0x80001a2e858b10a4d283a99c0a1ce95faab else 0) else (if j = 575 then 0x803aff79ba542502ca18ffd0c72560835b7 else 0))) else (if j < 580 then (if j < 578 then (if j = 577 then 0x803adf5d9c4861e46e34ffd237155f819af else 0) else (if j = 578 then 0x803b4f89b455ddf2ea7bffd1a6d16a859af else 0)) else (if j < 581 then (if j = 580 then 0x803b3f9d9747d9b476aaffd256d56a855a5 else 0) else (if j < 582 then (if j = 581 then 0x803a3f0dbd59a19495ddffd2f6b969809b5 else 0) else (if j = 582 then 0x803bbf4987545924ca91ffd3a69969829ab else 0)))))) else (if j < 598 then (if j < 590 then (if j < 587 then (if j < 586 then (if j = 583 then 0x803a8f45b35918249e6fffd3467573845a8 else 0) else (if j = 586 then 0x80384b9a0366ab9b1801e7dac5b56e859c4 else 0)) else (if j < 588 then (if j = 587 then 0x8030a8da2c85585ffc04c71a1641a68c5e4 else 0) else (if j = 588 then 0x8031e9463d72650d5c01c85a96519b8a5e0 else 0))) else (if j < 595 then (if j < 591 then (if j = 590 then 0x803dae757a64ae0700bbffdd74bd51809a4 else 0) else (if j = 591 then 0x80373b91f26d6f5a0c01dd5c25ad78861cc else 0)) else (if j < 596 then (if j = 595 then 0x803d0f513e6066e4fdc3ffdfa4955a7c592 else 0) else (if j < 597 then (if j = 596 then 0x803def0189676e242d30ffde9475558019f else 0) else (if j = 597 then 0x803e6ea1885a32a50102ffdf446d5081d94 else 0))))) else (if j < 652 then (if j < 646 then (if j < 632 then (if j = 598 then 0x803dbff9375126c37e3fffe2546d5d78d7a else 0) else (if j = 632 then 0x803ff1362ba71f675f1eacd029823c9a146 else 0)) else (if j < 650 then (if j = 646 then 0x803a7f4584596334220dffd2b6f159811b8 else 0) else (if j < 651 then (if j = 650 then 0x803a6f296f561d254a4affd3e6b15f819ae else 0) else (if j = 651 then 0x803aef418561d8242698ffd376616c859ad else 0)))) else (if j < 746 then (if j < 653 then (if j = 652 then 0x803b3f917a57161412e0ffd246a569889a7 else 0) else (if j = 653 then 0x803b2f3d755a8e0646deffd4863d758599f else 0)) else (if j < 749 then (if j = 746 then 0x80079d0801d618273e1791d0fca1118d241 else 0) else (if j < 750 then (if j = 749 then 0x800ade6401b09ab6e2428cd38b5d518de3d else 0) else (if j = 750 then 0x8007ef5801965c1736428f525b5d4a9263f else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 736 16 := by
  decide +kernel


private theorem pass752 :
    segment (fun k => checkPair 16 oHint uHint (16+k)) 752 15 := by
  decide +kernel


theorem checked : Rows 16 17 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368))))) (append_segment (append_segment (append_segment (append_segment pass384 (append_segment pass400 pass416)) (append_segment pass432 (append_segment pass448 pass464))) (append_segment (append_segment pass480 (append_segment pass496 pass512)) (append_segment pass528 (append_segment pass544 pass560)))) (append_segment (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))) (append_segment (append_segment pass672 (append_segment pass688 pass704)) (append_segment pass720 (append_segment pass736 pass752))))))

end Row016

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
