import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row663

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 716 then (if j < 681 then (if j < 676 then (if j < 674 then (if j < 673 then (if j = 672 then 0x803ff24a8c84984fe1466f93e698c8f82b9 else 0) else (if j = 673 then 0x803f42de6e8758affd29729296c8a9fd6bf else 0)) else (if j < 675 then (if j = 674 then 0x803ff20650a216bfdd377212c694b5f82d3 else 0) else (if j = 675 then 0x803ff2262aa39a1fb12672d40698b2f76c0 else 0))) else (if j < 678 then (if j < 677 then (if j = 676 then 0x803ff29217a2d70f596772546670d6f46ae else 0) else (if j = 677 then 0x803ff379f2a214ff7172739276a8bdfceb0 else 0)) else (if j < 679 then (if j = 678 then 0x803f14b5da8c596f595475d2c6dca6ffea2 else 0) else (if j < 680 then (if j = 679 then 0x803ff3b9bda1d90f55607453c6a8b8fbea1 else 0) else (if j = 680 then 0x803ff62928aa956e69ae7792b6c0baff68f else 0))))) else (if j < 686 then (if j < 683 then (if j < 682 then (if j = 681 then 0x803ff43157bf174edd6e7752f6a8a6fb6b6 else 0) else (if j = 682 then 0x803ff2dd93c0197f01557554a67cc0f2eb4 else 0)) else (if j < 684 then (if j = 683 then 0x803ff3dd6fc5d53e898576937680c3f52b6 else 0) else (if j < 685 then (if j = 684 then 0x803f98a0a0985abdfdad7a1376e4abffe7d else 0) else (if j = 685 then 0x803ff544f6c0983e4d9b77948690c8f6e91 else 0)))) else (if j < 713 then (if j < 687 then (if j = 686 then 0x803ff58c7ede59fdd98c7b148694aaf2eaf else 0) else (if j = 687 then 0x803ff478f5d2992e098978d55664ceedea6 else 0)) else (if j < 714 then (if j = 713 then 0x803eea8001b8d87c31eb7e1396dcadf9285 else 0) else (if j < 715 then (if j = 714 then 0x803fadf4056c1f0ca9bb7f53a710a1ffe65 else 0) else (if j = 715 then 0x803ff93004cd164c81fa7d9476a8c9f4a7b else 0)))))) else (if j < 734 then (if j < 723 then (if j < 718 then (if j < 717 then (if j = 716 then 0x803ff88023c658dd71ba7a1486acc3f7a81 else 0) else (if j = 717 then 0x80372a0801bddd7b15ec8098271905d3a62 else 0)) else (if j < 719 then (if j = 718 then 0x80350c34019f5d0a3a1c81d8a74925ce23f else 0) else (if j = 719 then 0x803c3b2801b219db3a0685d6e6ecf1e1649 else 0))) else (if j < 728 then (if j < 726 then (if j = 723 then 0x80315d70018ca0e96212859a67813cbe62e else 0) else (if j = 726 then 0x803ab38a0d80976f45c97b55274931ffdbe else 0)) else (if j < 729 then (if j = 728 then 0x803a15d63a6815af218f7a1477292effdd8 else 0) else (if j < 731 then (if j = 729 then 0x803ae4ce5365163f39b67b54775526ffdd0 else 0) else (if j = 731 then 0x8038f88f05005cfe3d7b7ed4a7a102f41fd else 0))))) else (if j < 740 then (if j < 737 then (if j < 735 then (if j = 734 then 0x803aa3dea159d83f6da37fd447651affdc8 else 0) else (if j = 735 then 0x803a84caaa5c548f898b7f13b7512bffdc7 else 0)) else (if j < 738 then (if j = 737 then 0x803ae3de6b79143f859a7d1487313cffdbb else 0) else (if j < 739 then (if j = 738 then 0x803c03b6c156568f89b27ed4276d1fffdc7 else 0) else (if j = 739 then 0x803b05aeb54c189f215f7d54673d15ffdde else 0)))) else (if j < 754 then (if j < 752 then (if j = 740 then 0x803b95871b29d9ff496f8313978501ffdd4 else 0) else (if j = 752 then 0x800015425a61a3692653646475b20ea461c else 0)) else (if j < 756 then (if j = 754 then 0x8000144a9263a289ca376225556a12a6e1a else 0) else (if j < 762 then (if j = 756 then 0x800014968b516179ea7c6125757a07ab211 else 0) else (if j = 762 then 0x800014aa9b5b209a46376166056e25a79fa else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 663 oHint uHint (663+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 663 oHint uHint (663+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 663 oHint uHint (663+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 663 oHint uHint (663+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 663 oHint uHint (663+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 663 oHint uHint (663+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 663 oHint uHint (663+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 663 oHint uHint (663+k)) 112 8 := by
  decide +kernel


theorem checked : Rows 663 664 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112)))

end Row663

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
