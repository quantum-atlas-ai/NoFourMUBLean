import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row545

private def oHint (j : Nat) : Nat := (if j < 569 then (if j < 565 then (if j < 563 then (if j = 562 then 0x4fe87823ff4fcd46624837e0469a4d68b7b else 0) else (if j < 564 then (if j = 563 then 0x4d69880fff408d46aa793321764e4569793 else 0) else (if j = 564 then 0x4ba9a81bff3a0e5696823321968e4864395 else 0))) else (if j < 567 then (if j < 566 then (if j = 565 then 0x4da9c8a7ff454d56325b3161c67e4969784 else 0) else (if j = 566 then 0x4829885bff38caf6a6a72ee3064a4f63f97 else 0)) else (if j < 568 then (if j = 567 then 0x5127d8cfff588a962631396066b65969b5b else 0) else (if j = 568 then 0x4be9490bff4b4a161e6131a2b65e4e68f78 else 0)))) else (if j < 573 then (if j < 571 then (if j < 570 then (if j = 569 then 0x4e684893ff4e09868a643721965e4d69774 else 0) else (if j = 570 then 0x4d2a4803ff408f76666b32e256422d6af9b else 0)) else (if j < 572 then (if j = 571 then 0x4ce97867ff4b0b766e6532a2a6163c6d38a else 0) else (if j = 572 then 0x4e2897c7ff4bccd6a2673921763a3869f8d else 0))) else (if j < 670 then (if j < 574 then (if j = 573 then 0x50e8a88bff588d55e22a36e1366e436eb6d else 0) else (if j = 574 then 0x4ca88857ff508d75e2523461e6924967f78 else 0)) else (if j < 671 then (if j = 670 then 0x482e9546bcaab081cdc7005e9a03ee85192 else 0) else (if j = 671 then 0x496eb346c68c3dd219d2005d9a2bed87d8f else 0)))))

private def uHint (j : Nat) : Nat := (if j < 724 then (if j < 648 then (if j < 583 then (if j < 580 then (if j < 577 then (if j = 576 then 0x803ff472ca80dabd0929ab59556e054e323 else 0) else (if j < 579 then (if j = 577 then 0x803ff502aa74150d3da5a71a85fa1544b14 else 0) else (if j = 579 then 0x803ff442b57695ae157fb2d7e582204a30a else 0))) else (if j < 581 then (if j = 580 then 0x803ff4d29e6c8f9e55eaaf19260e2f40afa else 0) else (if j < 582 then (if j = 581 then 0x803ff502ad88d0aee529a8d8658e2049b29 else 0) else (if j = 582 then 0x803ff5c67a83cbeea998a998a5f63a41b10 else 0)))) else (if j < 631 then (if j < 609 then (if j = 583 then 0x803e34e691824a6ffd82aed775c23648702 else 0) else (if j < 612 then (if j = 609 then 0x8035b6653b5d1b9ffe054e1ee629f7e19d1 else 0) else (if j = 612 then 0x803686055f641bfffdd7539c75f605e51d2 else 0))) else (if j < 646 then (if j = 631 then 0x803ff920a377b468fdb15db478e0fb969b7 else 0) else (if j < 647 then (if j = 646 then 0x803ff4a6639017cd2d6aa31ba5921848f18 else 0) else (if j = 647 then 0x803ff3a2ba80151e8569a59aa5ae0c48724 else 0))))) else (if j < 658 then (if j < 651 then (if j < 649 then (if j = 648 then 0x803ff366a8798f3fb1b6ad9965c22444f09 else 0) else (if j < 650 then (if j = 649 then 0x803b142e8f8acc3ffd74a39985ea22512f6 else 0) else (if j = 650 then 0x803ff4365e908d4f759ca51a95c22d43317 else 0))) else (if j < 652 then (if j = 651 then 0x803ff4aa46908fbf1d87ae58f5723e46303 else 0) else (if j < 654 then (if j = 652 then 0x803ff422557cd24e4df5b219b5ba3d422e7 else 0) else (if j = 654 then 0x803b946a56944ceffd6ca7d915a23250af0 else 0)))) else (if j < 712 then (if j < 710 then (if j = 658 then 0x803ff3224587155fb193a91e85a60c466e4 else 0) else (if j < 711 then (if j = 710 then 0x803ff78e187c0936c7d540ea990a6751265 else 0) else (if j = 711 then 0x80001bfd358b66457de1c44eb8ba525562b else 0))) else (if j < 721 then (if j < 720 then (if j = 712 then 0x80001a392f9b66064de7b7d058da575922a else 0) else (if j = 720 then 0x8000168d0b806629928f515169566e93a91 else 0)) else (if j < 722 then (if j = 721 then 0x800019316451a8d8b658541099a68f8be7d else 0) else (if j = 722 then 0x8000184d69522739468151d01996898e68d else 0)))))) else (if j < 736 then (if j < 730 then (if j < 727 then (if j < 725 then (if j = 724 then 0x800014f10f982569d28c541209365296696 else 0) else (if j < 726 then (if j = 725 then 0x80001625637867697a615590e96e7790e84 else 0) else (if j = 726 then 0x80001451308aa67a8a8c51d0893e6698e98 else 0))) else (if j < 728 then (if j = 727 then 0x800018d5b03cea39064c55cf09b69a8b680 else 0) else (if j < 729 then (if j = 728 then 0x8000179d7664e639565d5590a98a7c8fe80 else 0) else (if j = 729 then 0x800016516f65e61a327f528fa9767b94a90 else 0)))) else (if j < 733 then (if j < 731 then (if j = 730 then 0x80001c9609016e07761a5a4e59feaa83279 else 0) else (if j < 732 then (if j = 731 then 0x8006abd604006b788e356250799a8a85268 else 0) else (if j = 732 then 0x80001555787ea4d9ca7d55d0e9566692a94 else 0))) else (if j < 734 then (if j = 733 then 0x8000176db44ce6f98a74550f6996888e68d else 0) else (if j < 735 then (if j = 734 then 0x80001599b4672719ee62578f99727c9128a else 0) else (if j = 735 then 0x8000169dce64e4d982505a10597e748f281 else 0))))) else (if j < 763 then (if j < 739 then (if j < 737 then (if j = 736 then 0x80001a62081aaae862395b4e29da9e86e7d else 0) else (if j < 738 then (if j = 737 then 0x800014999684a41a5e5d5810e94a5b9628b else 0) else (if j = 738 then 0x800014cdc56465dab272574ee95e7495e90 else 0))) else (if j < 740 then (if j = 739 then 0x8000176dc7532849863359cf299a898ee7a else 0) else (if j < 751 then (if j = 740 then 0x8000178e0d3de9095a385dce29a68e8be7e else 0) else (if j = 751 then 0x8010dffc9065a684ca40b213d8022463e47 else 0)))) else (if j < 768 then (if j < 764 then (if j = 763 then 0x80001db95871674505c4ce0d98ba4a51a2e else 0) else (if j < 765 then (if j = 764 then 0x80001fa95354270465ecd64cb89e3b4f23a else 0) else (if j = 765 then 0x80001f957c48a9144ddcd20cb8a6434fe3d else 0))) else (if j < 770 then (if j < 769 then (if j = 768 then 0x80001b75568b25f60dc4c18f58ce4f5622a else 0) else (if j = 769 then 0x80001d953b7764a511facc0df89a4353635 else 0)) else (if j < 775 then (if j = 770 then 0x80001bad428ae3660df4bfcf98c24757232 else 0) else (if j = 775 then 0x80001bfd6c846694e5e6c2ce28ba5457631 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 545 oHint uHint (545+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 545 oHint uHint (545+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 545 oHint uHint (545+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 545 oHint uHint (545+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 545 oHint uHint (545+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 545 oHint uHint (545+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 545 oHint uHint (545+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 545 oHint uHint (545+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 545 oHint uHint (545+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 545 oHint uHint (545+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 545 oHint uHint (545+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 545 oHint uHint (545+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 545 oHint uHint (545+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 545 oHint uHint (545+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 545 oHint uHint (545+k)) 224 14 := by
  decide +kernel


theorem checked : Rows 545 546 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224))))

end Row545

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
