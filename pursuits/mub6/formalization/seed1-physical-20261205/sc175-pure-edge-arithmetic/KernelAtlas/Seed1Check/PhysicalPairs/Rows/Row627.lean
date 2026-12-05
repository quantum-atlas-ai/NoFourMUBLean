import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row627

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 669 then (if j < 644 then (if j < 638 then (if j < 635 then (if j < 634 then (if j = 633 then 0x803ffab9b84dad05f21e5a9a4d91e1a550b else 0) else (if j = 634 then 0x803ffb69e046ecc492445c195daa06a14fa else 0)) else (if j < 636 then (if j = 635 then 0x803ffcd97b452ca516335a9b9d9dd0a94f4 else 0) else (if j < 637 then (if j = 636 then 0x8000156569986938922c4c559b01e4a6635 else 0) else (if j = 637 then 0x800015e53da664691a2f4a54ab19f6a8227 else 0)))) else (if j < 641 then (if j < 639 then (if j = 638 then 0x80001629ae8ae9190dcf52d73aa9eba0a24 else 0) else (if j < 640 then (if j = 639 then 0x800015197c892cc93e034bd64afde0a5e34 else 0) else (if j = 640 then 0x800016315399239a26054c554af200a761a else 0))) else (if j < 642 then (if j = 641 then 0x80001478fea3a7f9b67043938b6decaea33 else 0) else (if j < 643 then (if j = 642 then 0x800015951d9fe4590a7f48d46b0df1aae31 else 0) else (if j = 643 then 0x8000154cd3ae2239ee8d42d2db61ffaf62a else 0))))) else (if j < 663 then (if j < 660 then (if j < 659 then (if j = 644 then 0x80001634faab1ed93e9c4893db0601ab628 else 0) else (if j = 659 then 0x8000185ddb7ddd780a3d739ffa4d74a09a2 else 0)) else (if j < 661 then (if j = 660 then 0x8000186a1b7323273dfd78207a797da0d72 else 0) else (if j < 662 then (if j = 661 then 0x80001811eb816266b23a765f3a8199a0574 else 0) else (if j = 662 then 0x80001965c98b1b476623789fda49899799d else 0)))) else (if j < 666 then (if j < 664 then (if j = 663 then 0x80001839d883d877d68f721fa9f17da05bb else 0) else (if j < 665 then (if j = 664 then 0x80001921ea7f5fa7161179e00a65879bd81 else 0) else (if j = 665 then 0x800019720391a026b5aa7be09ab99b90572 else 0))) else (if j < 667 then (if j = 666 then 0x800018e2178999973e2278611a2d8796d96 else 0) else (if j < 668 then (if j = 667 then 0x8000193e3485e09639ce7da14a599e9216f else 0) else (if j = 668 then 0x8000181e2d882246c5d777e0ea899e95975 else 0)))))) else (if j < 698 then (if j < 692 then (if j < 689 then (if j < 688 then (if j = 669 then 0x8000181deb909e062a6275df3a45ae9a186 else 0) else (if j = 688 then 0x803ffe712e5dacd39a16545b1d6deba9102 else 0)) else (if j < 690 then (if j = 689 then 0x803ffc45665a6cc52214541a3d9df9a2114 else 0) else (if j < 691 then (if j = 690 then 0x803ffbed60622a659e1554dc0d35dfa8d0d else 0) else (if j = 691 then 0x803ffb91c85369249e535adb0d5601a38f3 else 0)))) else (if j < 695 then (if j < 693 then (if j = 692 then 0x803ffd1d046567f5764a4f5c9d5df2a1519 else 0) else (if j < 694 then (if j = 693 then 0x803ffef4b05b2c44ee324fdc3d9dd6a7111 else 0) else (if j = 694 then 0x803d8ffcb2672ad3ae22541d0cd5d1ac516 else 0))) else (if j < 696 then (if j = 695 then 0x803e5ffc757269e40e284c1d7cd9d8ac925 else 0) else (if j < 697 then (if j = 696 then 0x803ffdf5455d28c40244565cbd2de3ab4f1 else 0) else (if j = 697 then 0x803ffcf15a4129d58e6c55dc8d7df39bd12 else 0))))) else (if j < 709 then (if j < 703 then (if j < 699 then (if j = 698 then 0x803daffcaa4b6ad4826555dced61d1a450f else 0) else (if j < 702 then (if j = 699 then 0x803cdffc91556824f26256de7cedbca9d0f else 0) else (if j = 702 then 0x803b7ffcc26925439667565e6c59dca891b else 0))) else (if j < 707 then (if j = 703 then 0x8037effc5569a6054259569f8be1c1a6d4b else 0) else (if j < 708 then (if j = 707 then 0x800014814ca766f88e6c49d3db4de4aae34 else 0) else (if j = 708 then 0x8000154502b4dce9aaad46d26b3e06ad22d else 0)))) else (if j < 765 then (if j < 763 then (if j = 709 then 0x800013b4e5b0e48966d24251eb95ecb2a37 else 0) else (if j < 764 then (if j = 763 then 0x80001e9e4309a416f5f0989ab681d99a210 else 0) else (if j = 764 then 0x800a9e9e580062b71a0f935cb6edc99620b else 0))) else (if j < 766 then (if j = 765 then 0x800dbe865c006526a604909ca75dcf93a01 else 0) else (if j < 769 then (if j = 766 then 0x800019a14743244a2e779ed575d62e9ba1e else 0) else (if j = 769 then 0x80001dbe25199fa7b221969b5631d699e22 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 627 oHint uHint (627+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 627 oHint uHint (627+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 627 oHint uHint (627+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 627 oHint uHint (627+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 627 oHint uHint (627+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 627 oHint uHint (627+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 627 oHint uHint (627+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 627 oHint uHint (627+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 627 oHint uHint (627+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 627 oHint uHint (627+k)) 144 12 := by
  decide +kernel


theorem checked : Rows 627 628 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144))))

end Row627

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
