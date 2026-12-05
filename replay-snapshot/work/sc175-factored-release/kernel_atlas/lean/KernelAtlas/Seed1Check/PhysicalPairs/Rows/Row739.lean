import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row739

private def oHint (j : Nat) : Nat := (if j < 772 then (if j < 768 then (if j < 764 then (if j = 763 then 0xc2310ffda11096acd181fe5642cd60c797b else 0) else (if j < 765 then (if j = 764 then 0xbbef7f99db0297acb191ffd652ed8bbd16a else 0) else (if j = 765 then 0xb52f9ffd9e0c97cbf9b5f99383dd72b919d else 0))) else (if j < 769 then (if j = 768 then 0xc5f17ffda019d5acd16eed5812cd62d5d67 else 0) else (if j < 770 then (if j = 769 then 0xcd2fce8dee0ad86df548ffdd0159b1cd0ff else 0) else (if j = 770 then 0xd832cffde106551e6924fd1ca0b9a6e7cda else 0)))) else (if j < 775 then (if j < 773 then (if j = 772 then 0xbdb0cffdaf0b167c79a1e91603f16fcb96b else 0) else (if j < 774 then (if j = 773 then 0xc2f18ffdbe14d4acb57be517432988da945 else 0) else (if j = 774 then 0xc7724ffdae1e942cd166d91953097ae5140 else 0))) else (if j < 776 then (if j = 775 then 0xc9f3bfb1b61255fd8158ffd8022d6fd154b else 0) else (if j < 777 then (if j = 776 then 0xc4f28fa9cd10545d696cffd6c22197d2138 else 0) else (if j = 777 then 0xb871ff11842d13fca99affd2a31171c4198 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 757 then (if j < 743 then (if j < 742 then (if j = 741 then 0x803ff4ea848c98899623f41cb3e64a4760c else 0) else (if j = 742 then 0x803ff50a5b70980ace6fee1cc4be3d43609 else 0)) else (if j < 752 then (if j = 743 then 0x803ff61ac28696497ddbee1b63d65f4662a else 0) else (if j < 755 then (if j = 752 then 0x803ff3e2a779191b860df41ca3f63e44a20 else 0) else (if j = 755 then 0x803ff472c869544bee3aed9c7426523fe30 else 0)))) else (if j < 759 then (if j < 758 then (if j = 757 then 0x803ff4aefc8bd32a55e4f6da639a5f4562c else 0) else (if j = 758 then 0x803ff52a9b8451e9d277f25b247e564320b else 0)) else (if j < 761 then (if j = 759 then 0x803ff532e579d17ae619f497b4ca4a42633 else 0) else (if j < 762 then (if j = 761 then 0x803ff483387dd66be554f7d9536a5546a4b else 0) else (if j = 762 then 0x803ff38f366c939d45aef518c3ee4640e64 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 739 oHint uHint (739+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 739 oHint uHint (739+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 739 oHint uHint (739+k)) 32 12 := by
  decide +kernel


theorem checked : Rows 739 740 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment pass000 (append_segment pass016 pass032))

end Row739

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
