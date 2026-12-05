import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row665

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 719 then (if j < 685 then (if j < 679 then (if j < 675 then (if j = 672 then 0x803cd2d6498758bf79727fd5969d2bffdd5 else 0) else (if j < 676 then (if j = 675 then 0x803ce2cde5a41a7f495583d5e6911bffdd2 else 0) else (if j = 676 then 0x803dc321d3a4973f1d918355e67d36ffdbf else 0))) else (if j < 682 then (if j = 679 then 0x803c44ad6ca4199e959585d646a932ffda6 else 0) else (if j < 683 then (if j = 682 then 0x803e03894cc0199ecd808796367524ffdba else 0) else (if j = 683 then 0x803d94d521c4d57e0db98a55768d31ffda9 else 0)))) else (if j < 715 then (if j < 686 then (if j = 685 then 0x803d7644a7c0189dd1cb8a56a6953bffd89 else 0) else (if j < 687 then (if j = 686 then 0x803e26ac28db5a3d71bf8fd6a6891dffd93 else 0) else (if j = 687 then 0x803f652ca0d418fe09b38c1696612bffd9e else 0))) else (if j < 717 then (if j < 716 then (if j = 715 then 0x803a0a2401bf17eb6e278fd826dd5dee16e else 0) else (if j = 716 then 0x803af97c01be1a0c6df28c97d6c550f5179 else 0)) else (if j < 718 then (if j = 717 then 0x80338abc01b31e0a66108e9aa72972d2195 else 0) else (if j = 718 then 0x8031ecac01989d99a6388edb275989cc581 else 0))))) else (if j < 735 then (if j < 729 then (if j < 723 then (if j = 719 then 0x80386bb401a79a6aa62b91d8e6fd57e2589 else 0) else (if j < 726 then (if j = 723 then 0x802f7dcc01866109062a8fdc27818abf996 else 0) else (if j = 726 then 0x803902f21d8a174eb5e08717b6fdb0ffcf9 else 0))) else (if j < 731 then (if j = 729 then 0x803904125e71d5feb1ce87571709a6ffd07 else 0) else (if j < 734 then (if j = 731 then 0x8039476f1d0a9bbe698d8b15f7496bffd33 else 0) else (if j = 734 then 0x8038f32aac6617cee1c08bd6f715a0ffcfb else 0)))) else (if j < 739 then (if j < 737 then (if j = 735 then 0x8038d412b868141f05a58b1686fdb0ffcf9 else 0) else (if j < 738 then (if j = 737 then 0x8039535a7b80d3eef5b3889736e5beffcf3 else 0) else (if j = 738 then 0x803a4332cf5fd61ef5cb8ad6c71da3ffcfb else 0))) else (if j < 754 then (if j < 740 then (if j = 739 then 0x803914e2be59d7eea57e8916e6f199ffd15 else 0) else (if j = 740 then 0x8039d4c32936992ebd8e8f16372d8affd06 else 0)) else (if j < 756 then (if j = 754 then 0x8000145a92612319e22e6b67055e48a59ab else 0) else (if j = 756 then 0x8000149e8d4e6239fe736a27355a43aa59f else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 665 oHint uHint (665+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 665 oHint uHint (665+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 665 oHint uHint (665+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 665 oHint uHint (665+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 665 oHint uHint (665+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 665 oHint uHint (665+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 665 oHint uHint (665+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 665 oHint uHint (665+k)) 112 6 := by
  decide +kernel


theorem checked : Rows 665 666 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112)))

end Row665

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
