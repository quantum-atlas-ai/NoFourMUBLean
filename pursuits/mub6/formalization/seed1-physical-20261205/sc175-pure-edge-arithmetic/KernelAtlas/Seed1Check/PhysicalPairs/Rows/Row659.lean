import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row659

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 719 then (if j < 683 then (if j < 677 then (if j < 674 then (if j < 673 then (if j = 672 then 0x803f42967d8117bffd5474d4365d0afe652 else 0) else (if j = 673 then 0x803db3825383587fc93d78538680fcffe4c else 0)) else (if j < 675 then (if j = 674 then 0x803f5262419d561ffd467753164cfcffe64 else 0) else (if j < 676 then (if j = 675 then 0x803fb26e1c9f197fe53277d44648f6ffe55 else 0) else (if j = 676 then 0x803ff2be0a9f962fa1747714862d16fda44 else 0)))) else (if j < 680 then (if j < 678 then (if j = 677 then 0x803e6415dd9cd4bf45867993766912ffe37 else 0) else (if j < 679 then (if j = 678 then 0x803d3575bb89195ef96b7bd4368907ffe25 else 0) else (if j = 679 then 0x803ec43dab9cd8af3d7279d4a6610bffe2c else 0))) else (if j < 681 then (if j = 680 then 0x803df6d118a4957e1dc27d9446751dffe0c else 0) else (if j < 682 then (if j = 681 then 0x803e94d147b7d70eb9817d14065103ffe35 else 0) else (if j = 682 then 0x803ff31586bc18af49617a54d62905fce45 else 0))))) else (if j < 713 then (if j < 685 then (if j < 684 then (if j = 683 then 0x803ff4295dc1d44ec9947bd3c62d0cffa3e else 0) else (if j = 684 then 0x803da92c91949a8dadc07fd5368914ffdf7 else 0)) else (if j < 686 then (if j = 685 then 0x803fe5a0e3bc577e81a97c95063915ffe19 else 0) else (if j < 687 then (if j = 686 then 0x803ff5ec6ad9d93e119980150628fcfda2f else 0) else (if j = 687 then 0x803ff4a4e6cf583e55987d55961516f8632 else 0)))) else (if j < 716 then (if j < 714 then (if j = 713 then 0x803d2af801b0d85c05fb83d546791afb5f6 else 0) else (if j < 715 then (if j = 714 then 0x803dee0c016c5e7c71cf851576ad0aff9df else 0) else (if j = 715 then 0x803ee98c01c5d5dc8a0982d5965526fa5f5 else 0))) else (if j < 717 then (if j = 716 then 0x803fc8f010c1184d8dca7f95664918ffe00 else 0) else (if j < 718 then (if j = 717 then 0x80368a5001b81d1b1df68498f6c94bd89fd else 0) else (if j = 718 then 0x80348c68019b1caa4a258599870166d29e0 else 0)))))) else (if j < 737 then (if j < 729 then (if j < 724 then (if j < 723 then (if j = 719 then 0x803b5b6801ab995b4e138a57a6c92de49e9 else 0) else (if j = 723 then 0x80313d94018920897a1888db07456fc2de2 else 0)) else (if j < 726 then (if j = 724 then 0x8039f3d9c396553f2dd08056f6bd93ffd4e else 0) else (if j < 728 then (if j = 726 then 0x803b03520189d6ef39ca8096c6dd7fffd5c else 0) else (if j = 728 then 0x803a35962673d4ef15947f5616c17cffd75 else 0)))) else (if j < 733 then (if j < 731 then (if j = 729 then 0x803b148e436fd58f2dba809616e974ffd6d else 0) else (if j < 732 then (if j = 731 then 0x803b583705031baed97683d4e73137ffd9b else 0) else (if j = 732 then 0x803a33723c7fd49f69c983d606e585ffd51 else 0))) else (if j < 734 then (if j = 733 then 0x803a74868c57964f61bb8455571168ffd6b else 0) else (if j < 735 then (if j = 734 then 0x803ad38a9565177f65a78515e6f16cffd63 else 0) else (if j = 735 then 0x803ac4829f67139f818e845576dd7dffd61 else 0))))) else (if j < 756 then (if j < 740 then (if j < 738 then (if j = 737 then 0x803b53a26381938f7d9b825636c18cffd57 else 0) else (if j < 739 then (if j = 738 then 0x803c536ab95f95df85b383d5c6fd6fffd63 else 0) else (if j = 739 then 0x803b2556a65817cf21638255f6d166ffd7b else 0))) else (if j < 752 then (if j = 740 then 0x803bb51b1335190f49738815371155ffd6f else 0) else (if j < 754 then (if j = 752 then 0x800014fa665e641976486266050246a99e9 else 0) else (if j = 754 then 0x800013f69f5fe32a262d5fe6f4b24dac1e7 else 0)))) else (if j < 759 then (if j < 757 then (if j = 756 then 0x80001446984d622a4a715f6734c644af9da else 0) else (if j < 758 then (if j = 757 then 0x8000156a7c6aa1b90e246365e53239a6df4 else 0) else (if j = 758 then 0x800015e64f62a048b27f6665256622a95f3 else 0))) else (if j < 761 then (if j = 759 then 0x800015ae735ba0890e6b636675522fa7de8 else 0) else (if j < 762 then (if j = 761 then 0x80001506a365a3d9d1d75ea6d4fe52a65ec else 0) else (if j = 762 then 0x8000145ea756a13a9e315ee794de4eaa9da else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 659 oHint uHint (659+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 659 oHint uHint (659+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 659 oHint uHint (659+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 659 oHint uHint (659+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 659 oHint uHint (659+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 659 oHint uHint (659+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 659 oHint uHint (659+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 659 oHint uHint (659+k)) 112 12 := by
  decide +kernel


theorem checked : Rows 659 660 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112)))

end Row659

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
