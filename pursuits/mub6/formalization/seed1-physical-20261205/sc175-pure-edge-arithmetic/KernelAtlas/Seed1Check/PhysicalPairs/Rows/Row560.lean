import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row560

private def oHint (j : Nat) : Nat := (if j < 603 then (if j < 601 then (if j < 600 then (if j = 599 then 0x3b948005c0afbd54f64780ea1a49f0022d3 else 0) else (if j = 600 then 0x47d5b005f4aef8557e4985691a11e715e99 else 0)) else (if j < 602 then (if j = 601 then 0x3f50e10178b6fe54724375a87aca34006be else 0) else (if j = 602 then 0x43cfa005b6be7f24262e7be50b7a2e006b5 else 0))) else (if j < 605 then (if j < 604 then (if j = 603 then 0x4c0d40a95fc4ffb4a21b6d246be67a00693 else 0) else (if j = 604 then 0x414ec26d4ab57f931e5c70667b8a2c006cd else 0)) else (if j < 606 then (if j = 605 then 0x470d90817ac4ff43fa377365db926000692 else 0) else (if j < 607 then (if j = 606 then 0x438ed10155bd7fb3c25e72a89b6e2e006a6 else 0) else (if j = 607 then 0x520a03012ac23ff34a1761214caea502a8f else 0)))))

private def uHint (j : Nat) : Nat := (if j < 769 then (if j < 751 then (if j < 712 then (if j < 711 then (if j = 575 then 0x80001a69ca9118155a80891fa899677da62 else 0) else (if j = 711 then 0x80001a5d6f932a46915b533566aa3394d2d else 0)) else (if j < 750 then (if j = 712 then 0x800018c16aa2eb37454b51b4468e3a9753a else 0) else (if j = 750 then 0x80001db0d96ce9a649db57b0e772248a566 else 0))) else (if j < 764 then (if j < 763 then (if j = 751 then 0x80023ffcc05bab2521d65f31977a1683964 else 0) else (if j = 763 then 0x80001b35b57aab4689344df656aa339652e else 0)) else (if j < 765 then (if j = 764 then 0x80001d85c4536995c17c547646f21b90532 else 0) else (if j < 768 then (if j = 765 then 0x80001cde0d48ec3611484eb5f6ea2c93933 else 0) else (if j = 768 then 0x80001921aa94eb276d234b7546823c99d39 else 0))))) else (if j < 773 then (if j < 771 then (if j < 770 then (if j = 769 then 0x80001c397c78e7160198587576f21d8f131 else 0) else (if j = 770 then 0x80001a31878d26f7057e54b446d62693143 else 0)) else (if j < 772 then (if j = 771 then 0x80001881ad9729e7415f5033b6ae3f9793c else 0) else (if j = 772 then 0x80001955dd7ce99761624e33e6ba3f9793e else 0))) else (if j < 775 then (if j < 774 then (if j = 773 then 0x8000189dd18ce837d1544db396ae3698d4c else 0) else (if j = 774 then 0x800017b9c49a29d80d3d4db2f6a23e9994e else 0)) else (if j < 776 then (if j = 775 then 0x80001a25b28d2a563155507536ca389552a else 0) else (if j < 777 then (if j = 776 then 0x80001a85bb8166e6bd7852f466f62392944 else 0) else (if j = 777 then 0x800019d1f483a9b711224cf4b6f62d94946 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 560 oHint uHint (560+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 560 oHint uHint (560+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 560 oHint uHint (560+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 560 oHint uHint (560+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 560 oHint uHint (560+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 560 oHint uHint (560+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 560 oHint uHint (560+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 560 oHint uHint (560+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 560 oHint uHint (560+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 560 oHint uHint (560+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 560 oHint uHint (560+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 560 oHint uHint (560+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 560 oHint uHint (560+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 560 oHint uHint (560+k)) 208 15 := by
  decide +kernel


theorem checked : Rows 560 561 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment pass112 (append_segment pass128 pass144)) (append_segment (append_segment pass160 pass176) (append_segment pass192 pass208))))

end Row560

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
