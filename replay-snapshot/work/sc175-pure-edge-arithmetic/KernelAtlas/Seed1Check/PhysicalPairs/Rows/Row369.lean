import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row369

private def oHint (j : Nat) : Nat := (if j < 572 then (if j < 550 then (if j < 543 then (if j < 534 then (if j < 532 then (if j = 531 then 0x7fbd9378e0ef7ff4716235969e6fac7c075 else 0) else (if j < 533 then (if j = 532 then 0x7dfda42c79f8fff375b12e996e3fc07cc54 else 0) else (if j = 533 then 0x7bbe33b87af67ff43da538d72e8fba75463 else 0))) else (if j < 535 then (if j = 534 then 0x777dc4387bf27ff4698a311b1e3b988443e else 0) else (if j < 536 then (if j = 535 then 0x707bc54457ebfff44d8e311d1e435b89c41 else 0) else (if j = 536 then 0x7f7f134508fffb84255e23579f9bd26ec75 else 0)))) else (if j < 546 then (if j < 544 then (if j = 543 then 0x797e04d821fffd7379e6299cddf3d57a837 else 0) else (if j < 545 then (if j = 544 then 0x7efe042870fffd5399c029591e7fed6c077 else 0) else (if j = 545 then 0x797b15d401f8fbc3021b319d2d73ab7b05b else 0))) else (if j < 548 then (if j < 547 then (if j = 546 then 0x763ed4ac56ffff73c18f1f9c6ecbc879445 else 0) else (if j = 547 then 0x707c45fc01f37f3379d62d1f1deb7c8ac1d else 0)) else (if j < 549 then (if j = 548 then 0x6eb447fc01d6f6042a2f46e14c2b0d8a07a else 0) else (if j = 549 then 0x73fab5fc01f23de36df334dc6e07777d85f else 0))))) else (if j < 565 then (if j < 553 then (if j < 551 then (if j = 550 then 0x707ae5cc01edfd6449e0395d2de76881849 else 0) else (if j < 552 then (if j = 551 then 0x68b956c801e6fb64adc932e16d9b348c83b else 0) else (if j = 552 then 0x6db6f73c01e277146e0f3aa24c8f3d89856 else 0))) else (if j < 563 then (if j < 562 then (if j = 553 then 0x6931b8b001cbf24542254c22fbe6d58bc8f else 0) else (if j = 562 then 0xb4920ffe3f49079a9d79ba8aa45de0d7202 else 0)) else (if j < 564 then (if j = 563 then 0xb211fffdf845ca1ab1a1bc4bc415bfdda05 else 0) else (if j = 564 then 0xb5925ffe1d3d0c2a8189b6c9b4add8dc601 else 0)))) else (if j < 568 then (if j < 566 then (if j = 565 then 0xb1523ffe1b4c4bd9ed79b60b4479cbd9a12 else 0) else (if j < 567 then (if j = 566 then 0xb1935ffdef464c1a0db0adccb475cade60b else 0) else (if j = 567 then 0xb0d37ffe4956c709ed6bae8c64adf3d0e09 else 0))) else (if j < 570 then (if j < 569 then (if j = 568 then 0xafd39ffe0f548b896d86ab8d1485d5d761b else 0) else (if j = 569 then 0xb0d3affe1351c7da219cb04d6451d9d6e0c else 0)) else (if j < 571 then (if j = 570 then 0xb711dffe1d44cd0a3570c208d431bddba20 else 0) else (if j = 571 then 0xb1129ffdfb51ca49f59bb7cd33e9b9da61e else 0)))))) else (if j < 696 then (if j < 689 then (if j < 633 then (if j < 573 then (if j = 572 then 0xb9932ffe2849488aa97dc0094419d8d9614 else 0) else (if j < 574 then (if j = 573 then 0xb3126ffe3b57c969c15cbbcb441dcfd3e23 else 0) else (if j = 574 then 0xb6d2fffe3e4ecb59a964b34a0491e4d7e17 else 0))) else (if j < 635 then (if j < 634 then (if j = 633 then 0x21d4d68d9c9dc896dbfff95b2b5c213c68b else 0) else (if j = 634 then 0x2413670de58948d667fff69b3b0c264667e else 0)) else (if j < 688 then (if j = 635 then 0x2cd136b5f183cb2683f6ffda6a541545aa8 else 0) else (if j = 688 then 0x3e10f7b609768b96dfb5ffd849805650692 else 0)))) else (if j < 692 then (if j < 690 then (if j = 689 then 0x2f92f779c89147272fcdffd93a684e4427f else 0) else (if j < 691 then (if j = 690 then 0x3452268da4a0477787d4ffd79a904b40aa0 else 0) else (if j = 691 then 0x29511675ce9b0656dbfffb18cb302a4069c else 0))) else (if j < 694 then (if j < 693 then (if j = 692 then 0x3b112755a5a783f7d7a7ffd6ea407a3ee96 else 0) else (if j = 693 then 0x3f9137a1d58b09a75f9cffd839846f48a97 else 0)) else (if j < 695 then (if j = 694 then 0x48d007b5dc808c67279dffd6b92c6e4fea9 else 0) else (if j = 695 then 0x4f1087a9a695c957df83ffd50928994c6a4 else 0))))) else (if j < 703 then (if j < 699 then (if j < 697 then (if j = 696 then 0x398f56bdc59688c70bd8ffd71a4441456b4 else 0) else (if j < 698 then (if j = 697 then 0x30503759cb97868703ceffd97a60453daa2 else 0) else (if j = 698 then 0x414f77de1476cb66ff9bffd8e928624b6a6 else 0))) else (if j < 701 then (if j < 700 then (if j = 699 then 0x41ced7598d9c4a8717b4ffd759a05843ac8 else 0) else (if j = 700 then 0x500fd8b9a089cae76b7bffd628d09c4cea4 else 0)) else (if j < 702 then (if j = 701 then 0x50ced8e583810ef6bf9affd618b87350ac7 else 0) else (if j = 702 then 0x49ce17a57ca348473bb1ffd4d9a875466c5 else 0)))) else (if j < 706 then (if j < 704 then (if j = 703 then 0x520f78112cab89a7c38fffd439309a466c7 else 0) else (if j < 705 then (if j = 704 then 0x5a0f791949968b276784ffd398a8b04f6b8 else 0) else (if j = 705 then 0x510e594d11a8c9272397ffd4e9089b452ca else 0))) else (if j < 747 then (if j < 745 then (if j = 706 then 0x600f0b88ba904e468397ffd3382cb651ecf else 0) else (if j = 745 then 0x5fceca5890ad8b97279bffd2088cba4b2df else 0)) else (if j < 769 then (if j = 747 then 0x6d114d2401a211367b76ef9277d8f5576da else 0) else (if j = 769 then 0x928f5e5c755d5587db2fffcd84851674726 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 463 then (if j < 459 then (if j < 440 then (if j < 421 then (if j = 420 then 0x803ff889428075b06724516a44ff5290d3f else 0) else (if j = 421 then 0x803ff7898d742304178f566bb50f379092f else 0)) else (if j < 458 then (if j = 440 then 0x803ff504c899ef289a7c5ee906b70d8112f else 0) else (if j = 458 then 0x803ff8b4fa76b85679df576cda3107999d5 else 0))) else (if j < 461 then (if j < 460 then (if j = 459 then 0x803ff7016d8cf1e5fe055fab1a7116959c6 else 0) else (if j = 460 then 0x803ff5b94b86b0d6927d5fac4a8d1a8d1ca else 0)) else (if j < 462 then (if j = 461 then 0x803ff7b50e8db265fe2d5f2d9a210f921c7 else 0) else (if j = 462 then 0x803ff6c5397e75a6722a542b1aed1a991c1 else 0)))) else (if j < 509 then (if j < 465 then (if j < 464 then (if j = 463 then 0x803ff69544986ed62e4156ebdae12f94dab else 0) else (if j = 464 then 0x803ff6c92973f66682515cac3a7107925d9 else 0)) else (if j < 508 then (if j = 465 then 0x803ff668f6813416c67b54acdad92091dc0 else 0) else (if j = 508 then 0x803ff771198270e7362a556cba8126935c8 else 0))) else (if j < 685 then (if j < 521 then (if j = 509 then 0x803ff748cc6b35f7c268532daa7d1a905d8 else 0) else (if j = 521 then 0x800015363d6e28eb9d4b8118e63276a41d7 else 0)) else (if j < 687 then (if j = 685 then 0x80001d30789c6744ce29cf94e7adf75ba24 else 0) else (if j < 719 then (if j = 687 then 0x80001b90c6a2a6154e1ac895b7ddf85ea1a else 0) else (if j = 719 then 0x80068ffc798626039233cf9817c1df601f5 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 369 oHint uHint (369+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 369 oHint uHint (369+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 369 oHint uHint (369+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 369 oHint uHint (369+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 369 oHint uHint (369+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 369 oHint uHint (369+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 369 oHint uHint (369+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 369 oHint uHint (369+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 369 oHint uHint (369+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 369 oHint uHint (369+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 369 oHint uHint (369+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 369 oHint uHint (369+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 369 oHint uHint (369+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 369 oHint uHint (369+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 369 oHint uHint (369+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 369 oHint uHint (369+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 369 oHint uHint (369+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 369 oHint uHint (369+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 369 oHint uHint (369+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 369 oHint uHint (369+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 369 oHint uHint (369+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 369 oHint uHint (369+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 369 oHint uHint (369+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 369 oHint uHint (369+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 369 oHint uHint (369+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 369 oHint uHint (369+k)) 400 14 := by
  decide +kernel


theorem checked : Rows 369 370 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)))) (append_segment (append_segment (append_segment pass208 (append_segment pass224 pass240)) (append_segment pass256 (append_segment pass272 pass288))) (append_segment (append_segment pass304 (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 pass400)))))

end Row369

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
