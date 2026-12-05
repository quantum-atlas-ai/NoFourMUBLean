import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row725

private def oHint (j : Nat) : Nat := (if j < 764 then (if j = 763 then 0xc2f32fedfa00590cf144ee1992d578d413d else 0) else (if j < 765 then (if j = 764 then 0xb4ef2eaa2f005acc3d70e21a53a5adbe94b else 0) else (if j = 765 then 0xafb0bfd1ea00597bc19ceb5684017ebd97f else 0)))

private def uHint (j : Nat) : Nat := (if j < 757 then (if j < 743 then (if j < 742 then (if j = 741 then 0x803ff55e96845719be24e498360a4139e48 else 0) else (if j = 742 then 0x803ff5726f67d6cafe6cdfd806d23735646 else 0)) else (if j < 752 then (if j = 743 then 0x803ff67ed57e94d9a5dedf16b5fe5539267 else 0) else (if j < 755 then (if j = 752 then 0x803ff45eb47097db9e11e2582636353825a else 0) else (if j = 755 then 0x803ff4ead461d32bf63edbd7d66a4933a69 else 0)))) else (if j < 759 then (if j < 758 then (if j = 757 then 0x803ff52f068491ca61eae59655c25239a64 else 0) else (if j = 758 then 0x803ff59aab7c9099fa76e49746664c36242 else 0)) else (if j < 761 then (if j = 759 then 0x803ff5b2ec72906aea20e755b64e3e39259 else 0) else (if j < 762 then (if j = 761 then 0x803ff50b3f76952be55de454f5be483be82 else 0) else (if j = 762 then 0x803ff42f3566528d15bee25745a2363b281 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 725 oHint uHint (725+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 725 oHint uHint (725+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 725 oHint uHint (725+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 725 oHint uHint (725+k)) 48 10 := by
  decide +kernel


theorem checked : Rows 725 726 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048))

end Row725

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
