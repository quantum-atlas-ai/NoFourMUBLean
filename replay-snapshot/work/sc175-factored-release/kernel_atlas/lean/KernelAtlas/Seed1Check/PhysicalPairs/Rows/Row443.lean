import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row443

private def oHint (j : Nat) : Nat := (if j = 519 then 0x4fd64b9540492e5007d6ac11e47ee43e314 else 0)

private def uHint (j : Nat) : Nat := (if j < 560 then (if j < 521 then (if j < 482 then (if j < 479 then (if j < 478 then (if j = 477 then 0x800018e60b652358b9c89a1ad68e4778220 else 0) else (if j = 478 then 0x8000178a1b6aa837d1e39499071a5c77620 else 0)) else (if j < 480 then (if j = 479 then 0x800017960173e45905c79558e6e6537de1a else 0) else (if j < 481 then (if j = 480 then 0x80001746066ee948c9ab9158f726667a216 else 0) else (if j = 481 then 0x80001765d97ce538120593d816d6667b227 else 0)))) else (if j < 485 then (if j < 483 then (if j = 482 then 0x800017d5c46e67089dfa90d926be6779e2b else 0) else (if j < 484 then (if j = 483 then 0x800017b6395328f889e0921a57264278e25 else 0) else (if j = 484 then 0x8000188df95ea41931e1945aa6a2437be2a else 0))) else (if j < 486 then (if j = 485 then 0x800015f5cc7fa93886088c56a73a757e626 else 0) else (if j < 520 then (if j = 486 then 0x80001819cf7321d8e60b9399469a4e7e630 else 0) else (if j = 520 then 0x80001812f27f54ea91227dae18019385d80 else 0))))) else (if j < 554 then (if j < 539 then (if j < 528 then (if j = 521 then 0x8000181ea08357fa69387eac67fd9489989 else 0) else (if j < 538 then (if j = 528 then 0x800019d6806ed7098d837feda759ac80d9d else 0) else (if j = 538 then 0x800018a1eb5aa698f5db9a5755329c90df5 else 0))) else (if j < 541 then (if j = 539 then 0x8000188dd96d676875ba9c58450e988f9f0 else 0) else (if j < 542 then (if j = 541 then 0x80001851aa63277915f99758854e86909fd else 0) else (if j = 542 then 0x800017e6086a2948859f9b5834d2b48e9eb else 0)))) else (if j < 557 then (if j < 555 then (if j = 554 then 0x8000187e5456e5c979759e9694babc949e0 else 0) else (if j < 556 then (if j = 555 then 0x8000181e866725c8f53aa057347ec7931d9 else 0) else (if j = 556 then 0x800018160955e93981a69a5794d2ba91de7 else 0))) else (if j < 558 then (if j = 557 then 0x800017be3361a4f919c19897c51aa1919f4 else 0) else (if j < 559 then (if j = 558 then 0x80001782516ee818956b9c98349ec0901e1 else 0) else (if j = 559 then 0x80001716286368194dae975874deb1911ee else 0)))))) else (if j < 671 then (if j < 589 then (if j < 585 then (if j < 561 then (if j = 560 then 0x800017ce7855e7a9c94f9c573472d1951db else 0) else (if j < 575 then (if j = 561 then 0x80001836175ea6b97d969b57c4d6a9945e7 else 0) else (if j = 575 then 0x803ff7b96b8d112d0621cc14666add3be23 else 0))) else (if j < 586 then (if j = 585 then 0x800784f66e9dce4ffcf778270881c69119b else 0) else (if j < 588 then (if j = 586 then 0x8007c5c66d998e4ffcd47b26a871b290dad else 0) else (if j = 588 then 0x800a05ca6393cd4ffd047e263849ac8e5c0 else 0)))) else (if j < 602 then (if j < 593 then (if j = 589 then 0x8000156a69a70d8f88e471e848e1c296578 else 0) else (if j < 599 then (if j = 593 then 0x800896024a9ccc1ffcfe78e6d889a78f5bb else 0) else (if j = 599 then 0x80001a72897892f9b9647f6de755a384d95 else 0))) else (if j < 658 then (if j = 602 then 0x80001a4a8676d3492d957f2db755b081598 else 0) else (if j < 670 then (if j = 658 then 0x803d15d92b94c71ffe97b1d74706b84663c else 0) else (if j = 670 then 0x803ff479ebbb19c3d777b3165ac1ecaac8c else 0))))) else (if j < 766 then (if j < 763 then (if j < 679 then (if j = 671 then 0x803ff2b1cdada3452354b7550addcfb4486 else 0) else (if j < 711 then (if j = 679 then 0x803a9f4c01a565375987aa4d0b1a80974ff else 0) else (if j = 711 then 0x800018bde467a6a5d66e9d2004d27765649 else 0))) else (if j < 764 then (if j = 763 then 0x80001ac6853265556a50a81f54ea6c63a3b else 0) else (if j < 765 then (if j = 764 then 0x8000fcbee9006484ee62b31ed4f65860a3b else 0) else (if j = 765 then 0x8006acf6e40065551a41ab5f058a4a66629 else 0)))) else (if j < 772 then (if j < 769 then (if j = 766 then 0x80386eddaf6bd4667e07ffdde7b18c5f131 else 0) else (if j < 771 then (if j = 769 then 0x80001a763c4423f55e80a89f54ca656224c else 0) else (if j = 771 then 0x80001796076ce666526598e0f4fa6e65249 else 0))) else (if j < 775 then (if j = 772 then 0x800019ba7a39e4a60266a3dff50a6662243 else 0) else (if j < 778 then (if j = 775 then 0x8000197a495065f53a68a2dff4b26f65647 else 0) else (if j = 778 then 0x80387efd996cd6f4de50ffdcf7d58663d2e else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 443 oHint uHint (443+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 443 oHint uHint (443+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 443 oHint uHint (443+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 443 oHint uHint (443+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 443 oHint uHint (443+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 443 oHint uHint (443+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 443 oHint uHint (443+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 443 oHint uHint (443+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 443 oHint uHint (443+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 443 oHint uHint (443+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 443 oHint uHint (443+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 443 oHint uHint (443+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 443 oHint uHint (443+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 443 oHint uHint (443+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 443 oHint uHint (443+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 443 oHint uHint (443+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 443 oHint uHint (443+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 443 oHint uHint (443+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 443 oHint uHint (443+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 443 oHint uHint (443+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 443 oHint uHint (443+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 443 oHint uHint (443+k)) 336 4 := by
  decide +kernel


theorem checked : Rows 443 444 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336)))))

end Row443

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
