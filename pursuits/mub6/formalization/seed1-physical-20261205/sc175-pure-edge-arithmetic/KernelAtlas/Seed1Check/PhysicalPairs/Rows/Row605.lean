import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row605

private def oHint (j : Nat) : Nat := (if j = 710 then 0x9e6f9225e7acaf0436de0b16cabbff65a21 else 0)

private def uHint (j : Nat) : Nat := (if j < 671 then (if j < 615 then (if j < 611 then (if j < 609 then (if j = 608 then 0x803ff62cc085b9280612522ffad94f8a582 else 0) else (if j < 610 then (if j = 609 then 0x803ff7b0487bfb1969da47314ac5549097e else 0) else (if j = 610 then 0x803ff5e1169d72a7260e4eef3b2d688d163 else 0))) else (if j < 613 then (if j < 612 then (if j = 611 then 0x803ff6c8d588b4489df247f01b0d688ed71 else 0) else (if j = 612 then 0x803ff654e98c32085a2053309aa96384d83 else 0)) else (if j < 614 then (if j = 613 then 0x803ff66941abecb6e1f656ef6ac17288966 else 0) else (if j = 614 then 0x803ff7892aa3eb67c9c04b6f8ae1808e963 else 0)))) else (if j < 648 then (if j < 617 then (if j < 616 then (if j = 615 then 0x803ff79d30a6f0f6ad974bee6b1d719415f else 0) else (if j = 616 then 0x803ff7d0cf8b7877cd9a53ef8a914f8e188 else 0)) else (if j < 647 then (if j = 617 then 0x803ff740888c7b27e1d54730eaf53f9b164 else 0) else (if j = 647 then 0x800016167495d70b955b72628961a68c1e6 else 0))) else (if j < 651 then (if j < 650 then (if j = 648 then 0x800015ea6d93515bf5b975623961ab89de3 else 0) else (if j = 650 then 0x80001706169fd06bfda276a14981b78e1ca else 0)) else (if j < 670 then (if j = 651 then 0x8000173a21a310baf9b974e239a9b58bdc1 else 0) else (if j = 670 then 0x803ff80dc66753c7039c4021386aa84aef6 else 0))))) else (if j < 768 then (if j < 762 then (if j < 712 then (if j < 711 then (if j = 671 then 0x803ff749ee529c57b34343a368fe92472c8 else 0) else (if j = 711 then 0x800015151e936729827e6116190e278d67d else 0)) else (if j < 759 then (if j = 712 then 0x800012ccd6b9a8ca16815f1718fe0f93681 else 0) else (if j = 759 then 0x80001919369ea864f648a24fd9eaa63d65f else 0))) else (if j < 764 then (if j < 763 then (if j = 762 then 0x8000176da89427794d67a750992a8d4be46 else 0) else (if j = 763 then 0x800017b5dc502738ee4c6794792e3f86e70 else 0)) else (if j < 765 then (if j = 764 then 0x800019ea191fe78882596913994e4c82274 else 0) else (if j = 765 then 0x8002bb3a620069f7de3c7093594a4e7ee68 else 0)))) else (if j < 772 then (if j < 770 then (if j < 769 then (if j = 768 then 0x800014f18d842609d65564d59906248e274 else 0) else (if j = 769 then 0x800017055c70a52936846215291e3589a81 else 0)) else (if j < 771 then (if j = 770 then 0x80001521498f6409de7d6215b9061c8fa83 else 0) else (if j = 771 then 0x80001345609966da0e7b6355a8fa198fa87 else 0))) else (if j < 774 then (if j < 773 then (if j = 772 then 0x800015fde256e679be7267139912368a683 else 0) else (if j = 773 then 0x80001495ba7e63aa426365d4e8fa1d8fa7f else 0)) else (if j < 775 then (if j = 774 then 0x800012a97ca0256a9663631648ea0595a7f else 0) else (if j = 775 then 0x8000159d9c79a6d91e666615791a2a8967b else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 605 oHint uHint (605+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 605 oHint uHint (605+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 605 oHint uHint (605+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 605 oHint uHint (605+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 605 oHint uHint (605+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 605 oHint uHint (605+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 605 oHint uHint (605+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 605 oHint uHint (605+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 605 oHint uHint (605+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 605 oHint uHint (605+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 605 oHint uHint (605+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 605 oHint uHint (605+k)) 176 2 := by
  decide +kernel


theorem checked : Rows 605 606 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176))))

end Row605

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
