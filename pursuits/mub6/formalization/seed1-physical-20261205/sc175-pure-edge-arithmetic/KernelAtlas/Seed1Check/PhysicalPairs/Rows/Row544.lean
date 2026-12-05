import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row544

private def oHint (j : Nat) : Nat := (if j < 568 then (if j < 565 then (if j < 563 then (if j = 562 then 0x51a9480bff534de68a2c2e6486222c79f5a else 0) else (if j < 564 then (if j = 563 then 0x5069f803ff464e06b6542aa655da1f7bf63 else 0) else (if j = 564 then 0x4daa581fff40ce96a65e28e666122276b6e else 0))) else (if j < 566 then (if j = 565 then 0x4fea8897ff4a4dd6523b27e6f5f6207cb57 else 0) else (if j < 567 then (if j = 566 then 0x4a2a3873ff3f4b669e8224a8d5ba2478b64 else 0) else (if j = 567 then 0x5228c8a7ff5acb66461d2ee4e636397b33b else 0)))) else (if j < 571 then (if j < 569 then (if j = 568 then 0x4d6a2907ff4e8a86364727a875c2237d348 else 0) else (if j < 570 then (if j = 569 then 0x5028f87bff518a769a482da675de2a7bb4a else 0) else (if j = 570 then 0x4feae7ffff464fc692432b2725c6057cf6f else 0))) else (if j < 573 then (if j < 572 then (if j = 571 then 0x4faa0857ff4ecc468e442b27d592137ff56 else 0) else (if j = 572 then 0x506957b3ff500d66ca4630a5c5c2157af68 else 0)) else (if j < 574 then (if j = 573 then 0x5369985fff5a4df632102f65d5e61c80747 else 0) else (if j = 574 then 0x4da9985bff538d8612382a66b6022279b59 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 710 then (if j < 616 then (if j < 598 then (if j < 580 then (if j < 579 then (if j = 576 then 0x803ff446b183997ce160971e056dfc65ad5 else 0) else (if j = 579 then 0x803ff41a9e7a55bdf19a9f1c658a1a616ba else 0)) else (if j < 581 then (if j = 580 then 0x803ff4929172d0edf9f09add96162a58ea6 else 0) else (if j < 583 then (if j = 581 then 0x803ff4ca9a8a90ce6d5e93dd458e1961ed8 else 0) else (if j = 583 then 0x803ff48689848b3fe5929d1b75aa355cec0 else 0)))) else (if j < 611 then (if j < 608 then (if j = 598 then 0x800018060188d5bb71a472df39d5f8aa12f else 0) else (if j < 609 then (if j = 608 then 0x8036e5b15b5fdc8ffdf94da24601f2e6d98 else 0) else (if j = 609 then 0x8036a6713f5f9a7ffe064a640615ede3d94 else 0))) else (if j < 612 then (if j = 611 then 0x803756516a5999dffe034ca29605f0e918e else 0) else (if j < 614 then (if j = 612 then 0x8037b63959631baffdd94ea1b5edfde8592 else 0) else (if j = 614 then 0x803756f97c6396cffdd14c2235edfeea989 else 0))))) else (if j < 650 then (if j < 647 then (if j < 631 then (if j = 616 then 0x803676416067da4ffdd349234605f5e619a else 0) else (if j = 631 then 0x803ff924997cb5286dc176f607b8d18e1ce else 0)) else (if j < 648 then (if j = 647 then 0x803ff392a884d46ded9d915fb5a20160ed2 else 0) else (if j < 649 then (if j = 648 then 0x803ff35a977e4fef19d29a1e05be1b5c2ba else 0) else (if j = 649 then 0x803df3c68c8dcaeffd9a949d65aa1c61ec7 else 0)))) else (if j < 655 then (if j < 653 then (if j = 650 then 0x803ff4125b924e6ec9ba909fa5ba235c6bf else 0) else (if j < 654 then (if j = 653 then 0x803c54965c8b877ffdd3991ca62e3e5aa9c else 0) else (if j = 654 then 0x803dc4125194cd2ffd8198dce5722f62ab8 else 0))) else (if j < 656 then (if j = 655 then 0x8036a4ba568f470ffdc994dc864e2a6628d else 0) else (if j < 657 then (if j = 656 then 0x80358472378eca1ffdcc995c565e3464a76 else 0) else (if j = 657 then 0x8033c526289a854ffdca919ce68a2e66a7e else 0)))))) else (if j < 731 then (if j < 725 then (if j < 721 then (if j < 720 then (if j = 710 then 0x803ff80a4c760b76c3743930488e4863620 else 0) else (if j = 720 then 0x80001681287b65e9da7a4396695267a124d else 0)) else (if j < 722 then (if j = 721 then 0x80001889815368192a4b441669a2859c22b else 0) else (if j < 724 then (if j = 722 then 0x800017e97e5426d99e6a4215e98e819de3d else 0) else (if j = 724 then 0x800015412190654a0a78479669324fa2259 else 0)))) else (if j < 728 then (if j < 726 then (if j = 725 then 0x800016456b7566c9be574755e96e729ea3d else 0) else (if j < 727 then (if j = 726 then 0x800014c53886261a927b4415293e63a5657 else 0) else (if j = 727 then 0x80001865b243e9295a434514f9b6949be2b else 0))) else (if j < 729 then (if j = 728 then 0x80001759816526199a534695f986769ea35 else 0) else (if j < 730 then (if j = 729 then 0x80001659726765fa426f4354e97676a2a46 else 0) else (if j = 730 then 0x80001b5a0e112c881e1347d4f9fea295e16 else 0))))) else (if j < 737 then (if j < 734 then (if j < 732 then (if j = 731 then 0x80020b5dfb006c08fe384a93e9ea9e97a1f else 0) else (if j < 733 then (if j = 732 then 0x800015a5787ae4e9fe6a47d5c952649fa4e else 0) else (if j = 733 then 0x80001755b05126a9c66145151992839d63c else 0))) else (if j < 735 then (if j = 734 then 0x800015e9a568669a0e574854c9767a9f23e else 0) else (if j < 736 then (if j = 735 then 0x800016b1be65e509ae484b15897e719d635 else 0) else (if j = 736 then 0x800019bdf927e9f8c63149d459de9998221 else 0)))) else (if j < 740 then (if j < 738 then (if j = 737 then 0x800015018981646a5e564a15894e5aa2a48 else 0) else (if j < 739 then (if j = 738 then 0x8000153dac6825ca9e664813e96673a3248 else 0) else (if j = 739 then 0x80001745b758a7a9ae3649d499a2859e22a else 0))) else (if j < 747 then (if j = 740 then 0x80001789eb47e83982364d53b9ae8d9b22b else 0) else (if j < 748 then (if j = 747 then 0x800ceffc418423f4b247add248663e6be1b else 0) else (if j = 748 then 0x800d2ffc3f84a5743a4bae11988a426ae1c else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 544 oHint uHint (544+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 544 oHint uHint (544+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 544 oHint uHint (544+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 544 oHint uHint (544+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 544 oHint uHint (544+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 544 oHint uHint (544+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 544 oHint uHint (544+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 544 oHint uHint (544+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 544 oHint uHint (544+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 544 oHint uHint (544+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 544 oHint uHint (544+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 544 oHint uHint (544+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 544 oHint uHint (544+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 544 oHint uHint (544+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 544 oHint uHint (544+k)) 224 15 := by
  decide +kernel


theorem checked : Rows 544 545 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224))))

end Row544

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
