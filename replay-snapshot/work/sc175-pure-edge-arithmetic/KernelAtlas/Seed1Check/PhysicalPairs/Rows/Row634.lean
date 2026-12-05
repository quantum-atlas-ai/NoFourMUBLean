import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row634

private def oHint (j : Nat) : Nat := (if j < 726 then (if j < 653 then (if j < 649 then (if j < 647 then (if j = 646 then 0x7db237be686250d44fff50927dfac06d1ab else 0) else (if j < 648 then (if j = 647 then 0x85b27952415eda4133ff6fcc6e52d85c1a7 else 0) else (if j = 648 then 0x836f89b6116314c29fff774e1d1ebd655b1 else 0))) else (if j < 651 then (if j < 650 then (if j = 649 then 0x897069fe135f9f8007f787496d56de585c1 else 0) else (if j = 650 then 0x7fae989a1264917477ff68d12ccab36d1b9 else 0)) else (if j < 652 then (if j = 651 then 0x7fef48162f678d0573ff63512cb2b2715c6 else 0) else (if j = 652 then 0x783097b6426c45172fff51d41d32ac7b59b else 0)))) else (if j < 721 then (if j < 654 then (if j = 653 then 0x7f6c38f1f96bc83653ff71d1cc0697735c0 else 0) else (if j < 720 then (if j = 654 then 0x862eb91a1166982237ff7ccd2c66c2641d7 else 0) else (if j = 720 then 0x6c4d6665d89473798cae4f500ffe9b8a50b else 0))) else (if j < 724 then (if j < 722 then (if j = 721 then 0x774d4629d69df3c910b259cdeffeab7e123 else 0) else (if j = 722 then 0x748d7611ec8ab3f964d85ece7ffe9c8050d else 0)) else (if j < 725 then (if j = 724 then 0x624dc775e789f349c47843106ffe8b9ccfa else 0) else (if j = 725 then 0x6b8d970a0b8ab3f95c7b528d9ffe9c91907 else 0))))) else (if j < 733 then (if j < 729 then (if j < 727 then (if j = 726 then 0x668cc749fc7fb369f08c4ecf0ffe8898cf6 else 0) else (if j < 728 then (if j = 727 then 0x754d46822b80b49934a6620c5ffea78310f else 0) else (if j = 728 then 0x750dd715e98bb3a95c9c580e2ffe8988d1f else 0))) else (if j < 731 then (if j < 730 then (if j = 729 then 0x718d2719ff7a73a9c0b35b4e3ffe828d107 else 0) else (if j = 730 then 0x7ccdd71e2479b5b8b0b1670beffea57c91e else 0)) else (if j < 732 then (if j = 731 then 0x7f4d375a5e5af62924c36ecb9ffe9d7a917 else 0) else (if j = 732 then 0x668db7c9fc7773c9b8934fcecffe839c0ef else 0)))) else (if j < 737 then (if j < 735 then (if j < 734 then (if j = 733 then 0x724da712176f348990c7618d7ffe8b8a4fd else 0) else (if j = 734 then 0x6b4d37ee226fb49984855a0c7ffe89988f5 else 0)) else (if j < 736 then (if j = 735 then 0x6fcdd881fe71b4a9648357cd1ffe7399904 else 0) else (if j = 736 then 0x79ce07e639633618fcae684bdffe8d8610e else 0))) else (if j < 739 then (if j < 738 then (if j = 737 then 0x674d18f5f175f3e9b4594c4d9ffe6ba68fe else 0) else (if j = 738 then 0x6ccc787e0d633479dc945d8c3ffe709d4f1 else 0)) else (if j < 740 then (if j = 739 then 0x73cd683a1e76b4c948655c8bbffe8392d13 else 0) else (if j = 740 then 0x728d38fe335db6392078644a8ffe7e978fc else 0))))))

private def uHint (j : Nat) : Nat := (if j < 676 then (if j < 671 then (if j = 670 then 0x80001a266c61d9370631be25b38db76667c else 0) else (if j < 672 then (if j = 671 then 0x8000192e77492387cdf0b8259379ba68e8d else 0) else (if j = 672 then 0x8000154ad57457cb4da55bee9639abacdb1 else 0))) else (if j < 781 then (if j < 767 then (if j = 676 then 0x800015467f8e95db1dbd577005e9b3addb6 else 0) else (if j = 767 then 0x800018e56b60a818823aa75a262e2d7aa1c else 0)) else (if j < 782 then (if j = 781 then 0x800019c5206a6588f233af18d6421d7fa09 else 0) else (if j = 782 then 0x800019d10679a7c84e11b3d816461e7f203 else 0))))

private theorem pass000 :
    segment (fun k => checkPair 634 oHint uHint (634+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 634 oHint uHint (634+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 634 oHint uHint (634+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 634 oHint uHint (634+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 634 oHint uHint (634+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 634 oHint uHint (634+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 634 oHint uHint (634+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 634 oHint uHint (634+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 634 oHint uHint (634+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 634 oHint uHint (634+k)) 144 5 := by
  decide +kernel


theorem checked : Rows 634 635 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144))))

end Row634

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
