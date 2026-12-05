import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row550

private def oHint (j : Nat) : Nat := (if j < 568 then (if j < 565 then (if j < 563 then (if j = 562 then 0x4e28b817ff534e05da5129a4d6ae4970f4b else 0) else (if j < 564 then (if j = 563 then 0x4ba97813ff460df60a7f22e6a67a407275a else 0) else (if j = 564 then 0x4aea080fff3e8ef616882526669a3e6db62 else 0))) else (if j < 566 then (if j = 565 then 0x4be9f89bff49ce159e6421672696407334d else 0) else (if j < 567 then (if j = 566 then 0x4669b85bff3dcba60aaf1da8d666446e75c else 0) else (if j = 567 then 0x4e6818c3ff5bcb558e41286536d25b7172d else 0)))) else (if j < 571 then (if j < 569 then (if j = 568 then 0x49a97903ff4ecae57e6f202886764373340 else 0) else (if j < 570 then (if j = 569 then 0x4ba8488fff524a45e67025a6c6864b71f40 else 0) else (if j = 570 then 0x4cea77f7ff451045ea6c26a746561e74f63 else 0))) else (if j < 573 then (if j < 572 then (if j = 571 then 0x4b295867ff4f4c55ce6c22a8263e3176b4e else 0) else (if j = 572 then 0x4ce8b7bbff4f8db6226b2c2606522e7275a else 0)) else (if j < 574 then (if j = 573 then 0x4f28c87bff5b8e4562342826268a3a7773a else 0) else (if j = 574 then 0x4b69384fff524e057e5e2766968e3e70f4b else 0)))))

private def uHint (j : Nat) : Nat := (if j < 658 then (if j < 616 then (if j < 582 then (if j < 579 then (if j < 577 then (if j = 576 then 0x803ff432bc7d9f6d2903ba5ca545835eafd else 0) else (if j = 577 then 0x803ff4ca9d701a7d357eb4de35bd9256aed else 0)) else (if j < 580 then (if j = 579 then 0x803ff3feab729b2e1555c15ae555a45aae7 else 0) else (if j < 581 then (if j = 580 then 0x803ff4a29266d59e25c7bc5c65cdb4526d6 else 0) else (if j = 581 then 0x803ff4c6a185161ef8f9b75bd559a15a703 else 0)))) else (if j < 609 then (if j < 583 then (if j = 582 then 0x803ff5aa6a7f124e716eb6dc15adbf536ea else 0) else (if j < 608 then (if j = 583 then 0x803e74aa8a7dd00ffd53bcda2585c457ee3 else 0) else (if j = 608 then 0x8036e5a55459de1ffe004b644661aae51b7 else 0))) else (if j < 611 then (if j = 609 then 0x8036869134585c1ffe0a47a65681a7e19af else 0) else (if j < 612 then (if j = 611 then 0x8037466167521b1ffe0c4a24d669a5e75ad else 0) else (if j = 612 then 0x8037362d575f1c9ffdde4ce3a651b8e51b3 else 0))))) else (if j < 648 then (if j < 632 then (if j < 631 then (if j = 616 then 0x803676595a61dbcffdd046256671aee45b7 else 0) else (if j = 631 then 0x803ff9208b74f6b8f5b36778c894819a1ca else 0)) else (if j < 646 then (if j = 632 then 0x803ff614ae972c48aa826e3a2864938a9d0 else 0) else (if j < 647 then (if j = 646 then 0x803ff47a568c5d1d1d41b11fa551915aeef else 0) else (if j = 647 then 0x803ff36aae7c99de9543b3de9579855a2fc else 0)))) else (if j < 651 then (if j < 649 then (if j = 648 then 0x803ff326a07454dfad8bbb9ca589a755ee5 else 0) else (if j < 650 then (if j = 649 then 0x803ab406868710dffd4eaf1c65c1b85fad4 else 0) else (if j = 650 then 0x803ff412558bd33f556db29e8579a9552ef else 0))) else (if j < 652 then (if j = 651 then 0x803ff48a3a8c15fed55dbc5c452dc5572dd else 0) else (if j < 654 then (if j = 652 then 0x803ff40a4876d87de9d8bf1d3579c153ec1 else 0) else (if j = 654 then 0x803b943e4f90d1effd3fb49bc56dc95ead1 else 0)))))) else (if j < 730 then (if j < 724 then (if j < 720 then (if j < 710 then (if j = 658 then 0x803f12ee378657effd76ba1d4569de506ca else 0) else (if j = 710 then 0x803ff7b61d7b49f64bd7312f88723565e5b else 0)) else (if j < 721 then (if j = 720 then 0x80001644ea8ea5499a915217e915f99da85 else 0) else (if j < 722 then (if j = 721 then 0x800018b540626748de6253578946199826f else 0) else (if j = 722 then 0x800017dd4a62a5d95e845116f93a179a27f else 0)))) else (if j < 727 then (if j < 725 then (if j = 724 then 0x800014acf2a564d9d68a56185905dc9ee8c else 0) else (if j < 726 then (if j = 725 then 0x800015a14688a6399e6555d7a926009b679 else 0) else (if j = 726 then 0x800013ed179965aa968852173901f2a228b else 0))) else (if j < 728 then (if j = 727 then 0x80001819945028793e54545649522597e72 else 0) else (if j < 729 then (if j = 728 then 0x800017115b7564d97e615457793a0a9b272 else 0) else (if j = 729 then 0x800015c9597624ea4a7e515699260a9f681 else 0))))) else (if j < 735 then (if j < 732 then (if j < 731 then (if j = 730 then 0x80001b99ed176ba7d6275815c9823491668 else 0) else (if j = 731 then 0x80021b75f3006b48f24659d4e96e3693a6c else 0)) else (if j < 733 then (if j = 732 then 0x800014e9608d23e9e27c56177919f49c288 else 0) else (if j < 734 then (if j = 733 then 0x800016cd9e5e6579b2755356593e1899a7f else 0) else (if j = 734 then 0x800014eda17825ca1e6256969926099ba7c else 0)))) else (if j < 738 then (if j < 736 then (if j = 735 then 0x800015f5bd74e369ba50585739360599a73 else 0) else (if j < 737 then (if j = 736 then 0x8000195df82fa8c8ba3f5895796e2e93e6d else 0) else (if j = 737 then 0x800014118693232a7e585797b915e89f67e else 0))) else (if j < 739 then (if j = 738 then 0x80001421b974a49ada6e5595f91a059fe81 else 0) else (if j < 740 then (if j = 739 then 0x80001691b665e689ca3757967946159aa6b else 0) else (if j = 740 then 0x8000168e0650e719ae3a5b5579461f9766e else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 550 oHint uHint (550+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 550 oHint uHint (550+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 550 oHint uHint (550+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 550 oHint uHint (550+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 550 oHint uHint (550+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 550 oHint uHint (550+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 550 oHint uHint (550+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 550 oHint uHint (550+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 550 oHint uHint (550+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 550 oHint uHint (550+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 550 oHint uHint (550+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 550 oHint uHint (550+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 550 oHint uHint (550+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 550 oHint uHint (550+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 550 oHint uHint (550+k)) 224 9 := by
  decide +kernel


theorem checked : Rows 550 551 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224))))

end Row550

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
