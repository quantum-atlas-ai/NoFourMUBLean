import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row648

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 685 then (if j < 677 then (if j < 673 then (if j < 672 then (if j = 663 then 0x800018a95e8912b82b218e57583cecc0a55 else 0) else (if j = 672 then 0x80001167c3715b2a99b356a7780700599cb else 0)) else (if j < 675 then (if j = 673 then 0x800012c39a701eda017b586717d7155c9b4 else 0) else (if j = 675 then 0x8000116752969e5a51725427a7ef225f99f else 0))) else (if j < 681 then (if j < 679 then (if j = 677 then 0x8000126b55845b9a1db15966180ef25d5d5 else 0) else (if j = 679 then 0x800012c70e8bde3a219a596637df05631b3 else 0)) else (if j < 682 then (if j = 681 then 0x800012dec3a89e398d93586627ef08631b3 else 0) else (if j < 683 then (if j = 682 then 0x80001136ebb31d8a39885466c81f1461da5 else 0) else (if j = 683 then 0x800011b6ecb19b19d1af56a6183ef85edc9 else 0))))) else (if j < 744 then (if j < 687 then (if j < 686 then (if j = 685 then 0x8000131e77ae9d69c5b75aa55806f4649c0 else 0) else (if j = 686 then 0x8000133e08d0dfc9399357a5d7f7166659f else 0)) else (if j < 741 then (if j = 687 then 0x800011d271c8dd49d1a45625d84706629af else 0) else (if j < 743 then (if j = 741 then 0x8000198a289a66b4458f9225c925857b59e else 0) else (if j = 743 then 0x800019f6479ae5e47d5296a609119176195 else 0)))) else (if j < 757 then (if j < 753 then (if j = 744 then 0x80001a32268ee5f385d194e618fd9f7818d else 0) else (if j = 753 then 0x800018f66f94e666291292e5b91d90781a2 else 0)) else (if j < 761 then (if j = 757 then 0x8000192a749964455d42922679259178193 else 0) else (if j < 777 then (if j = 761 then 0x800018f2ac93a55670da93e6b9159775193 else 0) else (if j = 777 then 0x800018028d7ae2a5ddeb8b5db6d35d409e8 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 648 oHint uHint (648+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 648 oHint uHint (648+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 648 oHint uHint (648+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 648 oHint uHint (648+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 648 oHint uHint (648+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 648 oHint uHint (648+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 648 oHint uHint (648+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 648 oHint uHint (648+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 648 oHint uHint (648+k)) 128 7 := by
  decide +kernel


theorem checked : Rows 648 649 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128))))

end Row648

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
