import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row621

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 662 then (if j < 641 then (if j < 637 then (if j < 634 then (if j = 633 then 0x803ffaddc64b2ab6162a6c5f4cee0e860f3 else 0) else (if j < 636 then (if j = 634 then 0x803ffb95ea44ea94ae4f6d9e2d1635824df else 0) else (if j = 636 then 0x800015b9809469684a185e190a061786e45 else 0))) else (if j < 639 then (if j = 637 then 0x8000163957a1a4c8da175c984a2e2788e32 else 0) else (if j < 640 then (if j = 639 then 0x8000156d9086acb8e5f65d598a021387245 else 0) else (if j = 640 then 0x800016816c9563e9d5f15e18ba122e89622 else 0)))) else (if j < 644 then (if j < 642 then (if j = 641 then 0x800014e91e9ea859665156976a6e1e8da40 else 0) else (if j < 643 then (if j = 642 then 0x800015f53c9ae4c8c2625b581a1a218b23d else 0) else (if j = 643 then 0x800015b8f4a92299aa6b5616ca762e8ee31 else 0))) else (if j < 660 then (if j < 659 then (if j = 644 then 0x8000168d1aa5df58fe7d5b17aa262f8c22d else 0) else (if j = 659 then 0x80001895ee851cd79e267f62c9cdd57d197 else 0)) else (if j < 661 then (if j = 660 then 0x8000189e2c7a62a6d5e683e359fddc7d569 else 0) else (if j = 661 then 0x80001845fe8821d64e2281e21a0df57d968 else 0))))) else (if j < 669 then (if j < 665 then (if j < 663 then (if j = 662 then 0x80001999df92da56ee0f8422a9d1eb74590 else 0) else (if j < 664 then (if j = 663 then 0x80001875ea8b57b76a787da27971e07d1af else 0) else (if j = 664 then 0x80001951fe871ee6a5fa8522d9ede678d76 else 0))) else (if j < 667 then (if j < 666 then (if j = 665 then 0x800019a616989f26459b87235a49f86e565 else 0) else (if j = 666 then 0x80001922279118d6d20c83a3d9b5e97398b else 0)) else (if j < 668 then (if j = 667 then 0x80001972438d9fc5cdbb8763ca01f273d61 else 0) else (if j = 668 then 0x800018623b8e619661c381e35a2df177167 else 0)))) else (if j < 697 then (if j < 689 then (if j = 669 then 0x80001861fd971d55c64a80e1f9e20a78977 else 0) else (if j < 691 then (if j = 689 then 0x803ffc597757ea954620669f2cf62d810fc else 0) else (if j = 691 then 0x803ffba1dd5066d4ca5e6d1fecb23283cda else 0))) else (if j < 708 then (if j < 707 then (if j = 697 then 0x803ffce9743e6795c2746660fcf21a80cf9 else 0) else (if j = 707 then 0x800014f566a1e7684a4f5c17aa4e168a644 else 0)) else (if j < 709 then (if j = 708 then 0x800015bd1faf5d596e8b58563a6a2c9062f else 0) else (if j = 709 then 0x8000143905ab24f91eac55d61a961c91642 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 621 oHint uHint (621+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 621 oHint uHint (621+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 621 oHint uHint (621+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 621 oHint uHint (621+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 621 oHint uHint (621+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 621 oHint uHint (621+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 621 oHint uHint (621+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 621 oHint uHint (621+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 621 oHint uHint (621+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 621 oHint uHint (621+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 621 oHint uHint (621+k)) 160 2 := by
  decide +kernel


theorem checked : Rows 621 622 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160))))

end Row621

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
