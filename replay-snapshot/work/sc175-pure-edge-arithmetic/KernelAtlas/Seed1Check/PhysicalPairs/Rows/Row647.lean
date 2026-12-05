import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row647

private def oHint (j : Nat) : Nat := (if j < 751 then (if j = 750 then 0xa86807fc4cffd53a5dc75c667a5012e0dff else 0) else (if j = 751 then 0xa567d84c1effd65a31da606699f41cd9e16 else 0))

private def uHint (j : Nat) : Nat := (if j < 715 then (if j < 681 then (if j < 675 then (if j < 672 then (if j = 663 then 0x800018b56c8852e84b089117883945b162d else 0) else (if j < 673 then (if j = 672 then 0x800010f3b9789caab5a04fe8b8635f6951e else 0) else (if j = 673 then 0x800012179b771fca456b51a8382b656cd18 else 0))) else (if j < 677 then (if j = 675 then 0x800010ef479d5f9a85614da8a8477770cf9 else 0) else (if j < 679 then (if j = 677 then 0x800011cb5b89dcda519d52a748634b6cd31 else 0) else (if j = 679 then 0x8000122b0f931f5a55865267582f5a74112 else 0)))) else (if j < 685 then (if j < 682 then (if j = 681 then 0x8000124ac6ad9f39d18151a7383b5974114 else 0) else (if j < 683 then (if j = 682 then 0x800010dae0b81eea61764de7d8736c734fd else 0) else (if j = 683 then 0x8000114ee8b59c69f99c4fe7388f536f522 else 0))) else (if j < 686 then (if j = 685 then 0x800012a677b3dea9eda253a6684f4b75d1c else 0) else (if j < 687 then (if j = 686 then 0x800012edfdd560e96d8350e6b83f6579500 else 0) else (if j = 687 then 0x8000119665cc9ec9f1914f66d8976074d05 else 0))))) else (if j < 753 then (if j < 741 then (if j < 716 then (if j = 715 then 0x80001521b4c5de78b1d658e538472e76539 else 0) else (if j < 717 then (if j = 716 then 0x80001525bac0600941a85665b81b3d7b523 else 0) else (if j = 717 then 0x800016b4ffd5231859b9586587f3507cd11 else 0))) else (if j < 743 then (if j = 741 then 0x800019b6349466244d989466b915fa7253b else 0) else (if j < 744 then (if j = 743 then 0x80001a1e52956544755f98e71906066d92e else 0) else (if j = 744 then 0x80001a523588e57399d696e718fa0d70927 else 0)))) else (if j < 766 then (if j < 757 then (if j = 753 then 0x8000192a728f65d6112794a6a90a096e141 else 0) else (if j < 761 then (if j = 757 then 0x800019627994a3b5455194a78916046e932 else 0) else (if j = 761 then 0x8000192eab8ee4c644f295a7c902106b132 else 0))) else (if j < 777 then (if j = 766 then 0x803ff86a490ac82ee33e72a2541c48f5ae6 else 0) else (if j < 778 then (if j = 777 then 0x80001826817d62b5f1dc851d079b985155d else 0) else (if j = 778 then 0x803ff86a430e0a2d7f6e7422541038fe2cf else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 647 oHint uHint (647+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 647 oHint uHint (647+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 647 oHint uHint (647+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 647 oHint uHint (647+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 647 oHint uHint (647+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 647 oHint uHint (647+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 647 oHint uHint (647+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 647 oHint uHint (647+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 647 oHint uHint (647+k)) 128 8 := by
  decide +kernel


theorem checked : Rows 647 648 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128))))

end Row647

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
