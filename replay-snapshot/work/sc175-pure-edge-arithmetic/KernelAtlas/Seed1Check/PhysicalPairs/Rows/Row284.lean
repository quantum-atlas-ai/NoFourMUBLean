import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row284

private def oHint (j : Nat) : Nat := (if j < 586 then (if j < 509 then (if j < 462 then (if j < 460 then (if j < 459 then (if j = 458 then 0x75b5051c5d9b999ffe4b6e88ef061a859cc else 0) else (if j = 459 then 0x7d341530a29a586ffe1b76c78f0a3c819ab else 0)) else (if j < 461 then (if j = 460 then 0x7b74c4f8829799fffe3b7c06df324b785ae else 0) else (if j = 461 then 0x74b5056c489f9a3ffe3574085f722d7b5b9 else 0))) else (if j < 464 then (if j < 463 then (if j = 462 then 0x7c73c50ca298574ffe3c77c7feda567cda8 else 0) else (if j = 463 then 0x7af42590879dd78ffe1e76c75f465e78da1 else 0)) else (if j < 465 then (if j = 464 then 0x797474b48396d9dffe4f79881ee2377c9bb else 0) else (if j < 508 then (if j = 465 then 0x76f46518659a593ffe5079c7ff1a5a72db3 else 0) else (if j = 508 then 0x7b74b5687697990ffe3975077efe437cdc2 else 0))))) else (if j < 515 then (if j < 511 then (if j < 510 then (if j = 509 then 0x7774d50455945acffe6478486eba3f771d4 else 0) else (if j = 510 then 0x6ff836ac4fad95ffd1f572850ffdfc7820c else 0)) else (if j < 513 then (if j = 511 then 0xd32d0d61816ac75ffd05c050e678a8fddaf else 0) else (if j < 514 then (if j = 513 then 0xd56c7d2d8962496fb51ec3d21670c3ffd6d else 0) else (if j = 514 then 0xdcedcd61835b89cffd1ace91a638e9ff934 else 0)))) else (if j < 519 then (if j < 517 then (if j = 515 then 0xdb6f7d89645ec86ffd38d7cfd680bdf7d63 else 0) else (if j = 517 then 0xd7ef6d8959640a4ffd10d511561886fc194 else 0)) else (if j < 584 then (if j = 519 then 0xda6f2d016c5aca9ffd40dd11267903eb529 else 0) else (if j < 585 then (if j = 584 then 0xba683b49b47b4a4ffce6a45576c100e45d4 else 0) else (if j = 585 then 0xc92a3c4da56b4bcfc4eaad946684c5ffd9b else 0)))))) else (if j < 637 then (if j < 594 then (if j < 589 then (if j < 587 then (if j = 586 then 0xc9ab2ca58d71c8bffcf6b6533680a5fadc0 else 0) else (if j = 587 then 0xb7686b699d83c59ffd1da4d586d0fadede9 else 0)) else (if j < 590 then (if j = 589 then 0xcdaa4c95a8668e3f84d3b454e614ddffd7d else 0) else (if j < 591 then (if j = 590 then 0xceabdcbd8a68cdbfacdcbed525d8a7ffd93 else 0) else (if j = 591 then 0xcfae8d85596d4abfa0fcc451b64c6affdd0 else 0)))) else (if j < 596 then (if j < 595 then (if j = 594 then 0xcb2c0cd187600f1e6938b6556670b1ffd80 else 0) else (if j = 595 then 0xd0ebdcc58e610f2f3cfac195c5d4c6ffd61 else 0)) else (if j < 598 then (if j = 596 then 0xd72dcd397f630b6ffcefc9d305d4b9fed7c else 0) else (if j < 636 then (if j = 598 then 0xd86f0d4d6953ccef295ace93b66cd4ffd19 else 0) else (if j = 636 then 0x398d2110d9bf1599cfff29d52ff1b37c27d else 0))))) else (if j < 691 then (if j < 642 then (if j < 641 then (if j = 637 then 0x3ccd9164dfb79639cff728d6affdc97ee45 else 0) else (if j = 641 then 0x3c8b80b8bebad81a5ff42b16bffdc083a31 else 0)) else (if j < 643 then (if j = 642 then 0x3d4ad154bcb616ba3fff2296bfc1af87a65 else 0) else (if j < 644 then (if j = 643 then 0x3f8b413cbbb3181a6fef25982ffdcd88a10 else 0) else (if j = 644 then 0x404a71c4baad96da4bff1d182fc5c18be3f else 0)))) else (if j < 707 then (if j < 697 then (if j = 691 then 0x48e0c7287cfb544736ca73932b48a85e3ff else 0) else (if j = 697 then 0x495de64cb2ffd2a73ed179555ae85969bff else 0)) else (if j < 708 then (if j = 707 then 0x418aa00501ba99b9d3e72f94efed9a86e5a else 0) else (if j < 709 then (if j = 708 then 0x4888c0e4e7af597a5fd424972ffdc8931ff else 0) else (if j = 709 then 0x46092004e8b55b6a63d62f16cfb9a88e220 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 544 then (if j < 365 then (if j < 304 then (if j < 296 then (if j < 294 then (if j = 293 then 0x80001b314a6725165a64b61876fee5519b8 else 0) else (if j < 295 then (if j = 294 then 0x80001b698f6a2a54ae1ab4d81702cf54dce else 0) else (if j = 295 then 0x80001b756e6a2eb565c3b357b6fecc569da else 0))) else (if j < 302 then (if j < 301 then (if j = 296 then 0x80001b35ad7070545da2b0976712c457de8 else 0) else (if j = 301 then 0x80001aa5916ae865ae27af986726d9555c9 else 0)) else (if j < 303 then (if j = 302 then 0x80001b09785e9f9692acb6d8a6eeec501b3 else 0) else (if j = 303 then 0x80001b9d7f53a915ae4bb7d7d6cee450dcb else 0)))) else (if j < 361 then (if j < 332 then (if j = 304 then 0x80001ab9c969ac2589b7b0181726ba5a1d8 else 0) else (if j < 360 then (if j = 332 then 0x80001af196652a0685d4b3184712c158dcb else 0) else (if j = 360 then 0x803ff7b33f51580bd1119090589e00682ea else 0))) else (if j < 363 then (if j < 362 then (if j = 361 then 0x803ff88aff4917fb45628990b88e196030a else 0) else (if j = 362 then 0x803ff74eed5c1d8b411e8c11f869ea68b02 else 0)) else (if j < 364 then (if j = 363 then 0x803ff5fb1d555d5c7911951178b1d9676e9 else 0) else (if j = 364 then 0x803ff82eb35c1c6a596e8911c889fa69af8 else 0))))) else (if j < 377 then (if j < 368 then (if j < 366 then (if j = 365 then 0x803ff7dad14f9acb497691d088f1f069ed7 else 0) else (if j < 367 then (if j = 366 then 0x803ff79315409b8c39348c916891fe5df15 else 0) else (if j = 367 then 0x803ff93ab93f9ddb294c87d0d8ddf26a2fb else 0))) else (if j < 371 then (if j < 369 then (if j = 368 then 0x803ff6cad444dc2c458b929178d5ed5deff else 0) else (if j = 369 then 0x803ff882863bdcab6dc08c112905f9606fc else 0)) else (if j < 376 then (if j = 371 then 0x803ff6b27162e16b05798d531899c96aafa else 0) else (if j = 376 then 0x803ff7d2ad4ba12b9d2e8e5178e5b5726f1 else 0)))) else (if j < 482 then (if j < 440 then (if j = 377 then 0x803ff8ba764ba00a9d808b51490dc6732e4 else 0) else (if j < 477 then (if j = 440 then 0x800017b50ea05fdad5d168ddea2a7dbbc8b else 0) else (if j = 477 then 0x803d6ffcfc8f9377c1a7ff17b5e26c2a5fb else 0))) else (if j < 535 then (if j < 531 then (if j = 482 then 0x803d4ffcb193970765befe98f5ee6425602 else 0) else (if j = 531 then 0x803b11f208d5ab18c149905aed0fff0d0a7 else 0)) else (if j < 536 then (if j = 535 then 0x803d338da3deaa1769888b5a3dc7ff0a4a0 else 0) else (if j = 536 then 0x803ff16535f030d7f9a98e5a7d8bcf0d8be else 0)))))) else (if j < 571 then (if j < 564 then (if j < 551 then (if j < 546 then (if j = 544 then 0x803c234124dbafa88585901bdcd3ff074b8 else 0) else (if j < 548 then (if j = 546 then 0x803b84415ed72cc825638c5b7d37ff084b2 else 0) else (if j = 548 then 0x803c46489dd92ce5b2338a5b4d33ff0bcab else 0))) else (if j < 562 then (if j < 553 then (if j = 551 then 0x803cc56d30db68e729b386da6ddfff088af else 0) else (if j = 553 then 0x803dc6f47bde69b63627861abdc7ff080b1 else 0)) else (if j < 563 then (if j = 562 then 0x803ffb2a014819e4fb3650ab2845c4c192a else 0) else (if j = 563 then 0x803ff9256f5a9fe64b4d566bb895b5be518 else 0)))) else (if j < 567 then (if j < 565 then (if j = 564 then 0x803ff8d9fc38a185df5b512a58c9c1c151d else 0) else (if j < 566 then (if j = 565 then 0x803ff951fb54df458b0650aa6899b4bf53f else 0) else (if j = 566 then 0x803ff7c1f64b20f71f1753e958c1d4c0518 else 0))) else (if j < 569 then (if j < 568 then (if j = 567 then 0x803ffbda6b5053a522d84baa5819d1c0d49 else 0) else (if j = 568 then 0x803ff9563f581ca5fac04fe8d869cfc1543 else 0)) else (if j < 570 then (if j = 569 then 0x803ffa61f35718b636fd52aa7835d7c1123 else 0) else (if j = 570 then 0x803ff8b5995ba5649f4f56aa588196c5d32 else 0))))) else (if j < 758 then (if j < 574 then (if j < 572 then (if j = 571 then 0x803ff929966c9ff5d6f857ea4835afc3132 else 0) else (if j < 573 then (if j = 572 then 0x803ffa39a0549ee5234957ea9821bec7112 else 0) else (if j = 573 then 0x803ffaf5ec67dc243ee4532a87fdaac394d else 0))) else (if j < 744 then (if j < 632 then (if j = 574 then 0x803ffa36514bdd7492f54ea918259dcc557 else 0) else (if j = 632 then 0x8000164a39ae47487ae98f6959b9648f521 else 0)) else (if j < 757 then (if j = 744 then 0x80001950ec82608393c46a55ca76be9f133 else 0) else (if j = 757 then 0x800018b56197dfa4d6e070d78a4eac95d3a else 0)))) else (if j < 767 then (if j < 759 then (if j = 758 then 0x8000193cf0895ed4379c6c565a82b99e927 else 0) else (if j < 766 then (if j = 759 then 0x800018b95b879f25131e6e176a1e93a0d41 else 0) else (if j = 766 then 0x8000152e077d22cd513b581df96280bc8f4 else 0))) else (if j < 781 then (if j < 779 then (if j = 767 then 0x800015a1f385e4bc453359de39668cb2109 else 0) else (if j = 779 then 0x8000154a158621cd690b565e59767cbacfd else 0)) else (if j < 782 then (if j = 781 then 0x80001629e58b63ac0528595e697e8bb1d05 else 0) else (if j = 782 then 0x80001661d29664fb3d1f5a5e899a92a9513 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 284 oHint uHint (284+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 284 oHint uHint (284+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 284 oHint uHint (284+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 284 oHint uHint (284+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 284 oHint uHint (284+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 284 oHint uHint (284+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 284 oHint uHint (284+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 284 oHint uHint (284+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 284 oHint uHint (284+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 284 oHint uHint (284+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 284 oHint uHint (284+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 284 oHint uHint (284+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 284 oHint uHint (284+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 284 oHint uHint (284+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 284 oHint uHint (284+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 284 oHint uHint (284+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 284 oHint uHint (284+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 284 oHint uHint (284+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 284 oHint uHint (284+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 284 oHint uHint (284+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 284 oHint uHint (284+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 284 oHint uHint (284+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 284 oHint uHint (284+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 284 oHint uHint (284+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 284 oHint uHint (284+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 284 oHint uHint (284+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 284 oHint uHint (284+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 284 oHint uHint (284+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 284 oHint uHint (284+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 284 oHint uHint (284+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 284 oHint uHint (284+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 284 oHint uHint (284+k)) 496 3 := by
  decide +kernel


theorem checked : Rows 284 285 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 pass240)))) (append_segment (append_segment (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304)) (append_segment (append_segment pass320 pass336) (append_segment pass352 pass368))) (append_segment (append_segment (append_segment pass384 pass400) (append_segment pass416 pass432)) (append_segment (append_segment pass448 pass464) (append_segment pass480 pass496)))))

end Row284

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
