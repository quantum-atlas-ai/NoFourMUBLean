import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row662

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 714 then (if j < 680 then (if j < 676 then (if j < 674 then (if j < 673 then (if j = 672 then 0x803f02626a88d88fbd578052667ceaffe51 else 0) else (if j = 673 then 0x803d333e408c192f71498451a6b8dcffe4b else 0)) else (if j < 675 then (if j = 674 then 0x803f023a2ba5d6ff9d4e84513680d9ffe63 else 0) else (if j = 675 then 0x803f324604a75a6f91398412867cd4ffe55 else 0))) else (if j < 678 then (if j < 677 then (if j = 676 then 0x803ff2a5f2a7171f597783d28654f1ff644 else 0) else (if j = 677 then 0x803e03f9c6a5158edd91865176a4efffe37 else 0)) else (if j < 679 then (if j = 678 then 0x803ca535a89199fea577885216d4e1ffe27 else 0) else (if j = 679 then 0x803e441d91a5598ee17b8612b69ce8ffe2d else 0)))) else (if j < 684 then (if j < 682 then (if j < 681 then (if j = 680 then 0x803db6c100ac562db1cf8ad1f6c8f3ffe0f else 0) else (if j = 681 then 0x803e74c129c097ce518e8b11c6a4d6ffe37 else 0)) else (if j < 683 then (if j = 682 then 0x803ff30d67c419aef9668792d660dcfde47 else 0) else (if j = 683 then 0x803ff4393ec9d53e599d8a119670e1ffa3f else 0))) else (if j < 686 then (if j < 685 then (if j = 684 then 0x803d4928779adb5d4dcd8d52c6e8e6ffdfd else 0) else (if j = 685 then 0x803fb5b8c1c4187e19b28a52d684ebffe1c else 0)) else (if j < 687 then (if j = 686 then 0x803ff61842e11a4d9da58f12c684cafce33 else 0) else (if j < 713 then (if j = 687 then 0x803ff4d8c4d5995de99e8b939658ebf7e34 else 0) else (if j = 713 then 0x803b2b0c01b2d9bb3e0b9193a704f7f25fd else 0)))))) else (if j < 731 then (if j < 718 then (if j < 716 then (if j < 715 then (if j = 714 then 0x803c2e20016c9fcbc9de91139728e9f95ea else 0) else (if j = 715 then 0x803c99c801c5d78bb615901436d109f05fb else 0)) else (if j < 717 then (if j = 716 then 0x803e091401c4999ce1d98cd3a6b4f6f9606 else 0) else (if j = 717 then 0x80350a7801b81e1a8e018e57d72d32d1e03 else 0))) else (if j < 723 then (if j < 719 then (if j = 718 then 0x80333c8c019b1da9c62d8e9867614dcc5e8 else 0) else (if j = 719 then 0x803a2b8801ac5a7abe1c911676fd1de15f2 else 0)) else (if j < 726 then (if j = 723 then 0x80303dbc018861490a208f1a27955bbddea else 0) else (if j < 729 then (if j = 726 then 0x8039333e2383178ecdd886d4772969ffd6b else 0) else (if j = 729 then 0x803964666769565ec9c58713c7355effd7a else 0))))) else (if j < 738 then (if j < 735 then (if j < 734 then (if j = 731 then 0x803927f727005c9e49838a53277d29fc1a7 else 0) else (if j = 734 then 0x8039438ab35d984ef5b68b93974554ffd71 else 0)) else (if j < 737 then (if j = 735 then 0x8039246ebc5fd4af159c8ad3173164ffd70 else 0) else (if j = 737 then 0x8039839e7d7ad45f0dac8893d71574ffd66 else 0))) else (if j < 740 then (if j < 739 then (if j = 738 then 0x803a937ad159169f0dc38a93774d59ffd70 else 0) else (if j = 739 then 0x8039854ac650988eb5738913b7214fffd88 else 0)) else (if j < 754 then (if j = 740 then 0x803a352f2b2e19eed1838e92f7653dffd7c else 0) else (if j < 756 then (if j = 754 then 0x800014768764a299b2386d64959219a61ea else 0) else (if j = 756 then 0x800014ba815261a9ce7d6c64b59611aade0 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 662 oHint uHint (662+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 662 oHint uHint (662+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 662 oHint uHint (662+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 662 oHint uHint (662+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 662 oHint uHint (662+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 662 oHint uHint (662+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 662 oHint uHint (662+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 662 oHint uHint (662+k)) 112 9 := by
  decide +kernel


theorem checked : Rows 662 663 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112)))

end Row662

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
