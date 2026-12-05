import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row533

private def oHint (j : Nat) : Nat := (if j < 569 then (if j < 565 then (if j < 563 then (if j = 562 then 0x4e28e7fbff568e36123a2028263a347bb44 else 0) else (if j < 564 then (if j = 563 then 0x4ce9a7f3ff4a4e464e5f1c6a15ee257df4d else 0) else (if j = 564 then 0x4a6a1807ff448ee63a6a1aea16262878b57 else 0))) else (if j < 567 then (if j < 566 then (if j = 565 then 0x4c2a287fff4e4e35da48196ac60e277eb41 else 0) else (if j = 566 then 0x46a9c857ff43cbb6328e14ecd5d22a7af4d else 0)) else (if j < 568 then (if j = 567 then 0x4de8489bff5e8bd5be2d1ee8865a477c725 else 0) else (if j = 568 then 0x4969a8e7ff52cb15b65617ac55e22c7ef34 else 0)))) else (if j < 572 then (if j < 570 then (if j = 569 then 0x4c288867ff550ad626561e6a15fa337d336 else 0) else (if j < 571 then (if j = 570 then 0x4cea97e3ff4a90362a4c1eeab5d2067f759 else 0) else (if j = 571 then 0x4c29983fff528cc61e4f1d6b85a61781f42 else 0))) else (if j < 574 then (if j < 573 then (if j = 572 then 0x4ce8f79fff538dd66252242935d2197cf53 else 0) else (if j = 573 then 0x4f69284bff5dce85b61c216955fe2381f33 else 0)) else (if j < 773 then (if j = 574 then 0x4a294843ff56cdf59a471cea26162b7b344 else 0) else (if j = 773 then 0x65ae42af8b55d48c6e0b18bff5915fcbdaf else 0)))))

private def uHint (j : Nat) : Nat := (if j < 727 then (if j < 646 then (if j < 580 then (if j < 577 then (if j = 576 then 0x803ff41ea9825ecd390d9920e4c1c96fed5 else 0) else (if j < 579 then (if j = 577 then 0x803ff4c688751a3d1d8792a2a539d7692c1 else 0) else (if j = 579 then 0x803ff3ea9a76dabe1d5d9f5f54d5ec6c6bb else 0))) else (if j < 631 then (if j < 581 then (if j = 580 then 0x803ff4a27e6b157e05d299a0f555fa64ea6 else 0) else (if j = 581 then 0x803ff4be8e8995aef105946074d5e76ced7 else 0)) else (if j < 632 then (if j = 631 then 0x803ff9d4897036d875ba74b8077c95915f8 else 0) else (if j = 632 then 0x803ff6eca792eb583e917bb8d74ca482e04 else 0)))) else (if j < 721 then (if j < 647 then (if j = 646 then 0x803ff47e3f915d1d01498fa424c9d66d6c3 else 0) else (if j < 720 then (if j = 647 then 0x803ff35a9c81595e954d926304e9c86bad5 else 0) else (if j = 720 then 0x80001680e6886569ce91375b491229a8e60 else 0))) else (if j < 725 then (if j < 722 then (if j = 721 then 0x800018dd435be7a9065f361bb95245a4e40 else 0) else (if j = 722 then 0x800018114b5c26198a83345b194244a6651 else 0)) else (if j < 726 then (if j = 725 then 0x800015e53e83a669c6653b1ae92633a6a50 else 0) else (if j = 726 then 0x800014350994e5bac28a385a090226ace68 else 0))))) else (if j < 734 then (if j < 730 then (if j < 728 then (if j = 727 then 0x800018458e4c28c96251369a895e54a4e3f else 0) else (if j < 729 then (if j = 728 then 0x8000173d56706519a261391b194238a6e47 else 0) else (if j = 729 then 0x800016014e72251a727f35da192e3aaae57 else 0))) else (if j < 732 then (if j < 731 then (if j = 730 then 0x80001bb1f611ec17f621375b099a609fa2c else 0) else (if j = 731 then 0x80026b65f0006b7916423b19f9825fa0e31 else 0)) else (if j < 733 then (if j = 732 then 0x8000152d5a87e3fa067c3b9a991628a7260 else 0) else (if j = 733 then 0x800017019a59a5a9d27436da594647a624f else 0)))) else (if j < 737 then (if j < 735 then (if j = 734 then 0x8000152d9674a5fa3e623b59f92a3da7250 else 0) else (if j < 736 then (if j = 735 then 0x80001629b770e399d6513ddaa93a36a5247 else 0) else (if j = 736 then 0x80001979f82be908d63c39da397e5ca1a34 else 0))) else (if j < 739 then (if j < 738 then (if j = 737 then 0x80001451788f234aa25b3e5a69161da9e59 else 0) else (if j = 738 then 0x80001459a972a4cafa6e3b19092239aae58 else 0)) else (if j < 740 then (if j = 739 then 0x800016b9a863a6d9ea363b5a195247a6e3c else 0) else (if j = 740 then 0x800016b5fb4f2749ca383ed9595651a3e3b else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 533 oHint uHint (533+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 533 oHint uHint (533+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 533 oHint uHint (533+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 533 oHint uHint (533+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 533 oHint uHint (533+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 533 oHint uHint (533+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 533 oHint uHint (533+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 533 oHint uHint (533+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 533 oHint uHint (533+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 533 oHint uHint (533+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 533 oHint uHint (533+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 533 oHint uHint (533+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 533 oHint uHint (533+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 533 oHint uHint (533+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 533 oHint uHint (533+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 533 oHint uHint (533+k)) 240 10 := by
  decide +kernel


theorem checked : Rows 533 534 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 pass240))))

end Row533

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
