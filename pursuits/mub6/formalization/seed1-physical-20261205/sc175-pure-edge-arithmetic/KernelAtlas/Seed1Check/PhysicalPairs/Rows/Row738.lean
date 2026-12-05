import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row738

private def oHint (j : Nat) : Nat := (if j < 768 then (if j < 764 then (if j = 763 then 0xc62fce45922898cd7d53ffd8c1f161c598a else 0) else (if j < 765 then (if j = 764 then 0xc02e2dfdcb1a59ad5162ffd8b21d8bbd178 else 0) else (if j = 765 then 0xba2f1e89951f98ccd58bffd553096ab95a2 else 0))) else (if j < 773 then (if j < 772 then (if j = 768 then 0xd4b2cf618422d70e3520ffd9c0f94edf168 else 0) else (if j = 772 then 0xcd72af89970e175df95dffd7322158d5961 else 0)) else (if j < 777 then (if j = 773 then 0xd6741ffdac12d57e651efd9860ed73ea937 else 0) else (if j = 777 then 0xbab0ad85833fd60d3171ffd4f29173c01a2 else 0))))

private def uHint (j : Nat) : Nat := (if j < 758 then (if j < 755 then (if j = 752 then 0x803ff40aa079d9dbf9e0cadc5571cf5f670 else 0) else (if j < 757 then (if j = 755 then 0x803ff492c26a152c4213c45c4595e65a67e else 0) else (if j = 757 then 0x803ff4caf38b53fad1bece9a2501f35fe79 else 0))) else (if j < 761 then (if j < 759 then (if j = 758 then 0x803ff53e938612ca464accdaf5c1ed5c655 else 0) else (if j = 759 then 0x803ff54edc7a924b51f2d5973615eb58a6b else 0)) else (if j < 762 then (if j = 761 then 0x803ff4af2b7c171c5538ccd924f9e761e97 else 0) else (if j = 762 then 0x803ff3d3256bd45d699dd757e559e956696 else 0))))

private theorem pass000 :
    segment (fun k => checkPair 738 oHint uHint (738+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 738 oHint uHint (738+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 738 oHint uHint (738+k)) 32 13 := by
  decide +kernel


theorem checked : Rows 738 739 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment pass000 (append_segment pass016 pass032))

end Row738

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
