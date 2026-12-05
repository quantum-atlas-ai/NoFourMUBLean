import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row666

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 717 then (if j < 683 then (if j < 677 then (if j < 675 then (if j < 674 then (if j = 672 then 0x803e72466388191fd15b79d7f658c1ffe44 else 0) else (if j = 674 then 0x803e522a21a4d7afb5507d975650afffe53 else 0)) else (if j < 676 then (if j = 675 then 0x803ea235fda69adfa13c7d984648adffe45 else 0) else (if j = 676 then 0x803f727deaa717af7d787cd85628c7ffe36 else 0))) else (if j < 680 then (if j < 679 then (if j = 677 then 0x803d63e9b9a5562ef1917f97a668c8ffe26 else 0) else (if j = 679 then 0x803dc40d86a5d9fef57c7f98a65cc4ffe1c else 0)) else (if j < 681 then (if j = 680 then 0x803d26c0eaae96cdbdcf84187674d2ffdf9 else 0) else (if j < 682 then (if j = 681 then 0x803dd4bd1ac1185e658f84585654b2ffe21 else 0) else (if j = 682 then 0x803fd2e15dc4da0f296680d8b624b0ffe36 else 0))))) else (if j < 687 then (if j < 685 then (if j < 684 then (if j = 683 then 0x803f341d33c9d5ee759e83181630b9ffe2b else 0) else (if j = 684 then 0x803cd9285a9f9bbd55d086994684c9ffde5 else 0)) else (if j < 686 then (if j = 685 then 0x803f159cb6c4d8fe2db38399163cc8ffe07 else 0) else (if j = 686 then 0x803fe60030e2da9dd5a588d93628a0ffe1c else 0))) else (if j < 714 then (if j < 710 then (if j = 687 then 0x803ff4a4b6d759ae259d85197614bffae22 else 0) else (if j = 710 then 0x8000186e3c8251451754aeadb61da4675a0 else 0)) else (if j < 715 then (if j = 714 then 0x8039bda801759ffb89e58a5a36cce7f11d4 else 0) else (if j < 716 then (if j = 715 then 0x803b59a401c5d83bb61489da6684f3ee1e4 else 0) else (if j = 716 then 0x803ca8fc01c49a3ccdda8699f668e1f65ef else 0)))))) else (if j < 737 then (if j < 726 then (if j < 719 then (if j < 718 then (if j = 717 then 0x80345a5c01b85e4a96018a1c56e922d15f0 else 0) else (if j = 718 then 0x80327c5c019cdde9ca2c8a5cb71d41cb1d6 else 0)) else (if j < 723 then (if j = 719 then 0x80390b5c01acdafac21b8d9ab6c10de01e0 else 0) else (if j = 723 then 0x802fbd8c018aa1591a208c5d775551bdddb else 0))) else (if j < 731 then (if j < 729 then (if j = 726 then 0x8039933a128517eef1d4811936c95effd59 else 0) else (if j = 729 then 0x8039946a566b56bee5c18198a6d151ffd69 else 0)) else (if j < 734 then (if j = 731 then 0x8039e7fb18005cde8d7c8557b71110ff998 else 0) else (if j < 735 then (if j = 734 then 0x80398386a45fd89f19b0861886dd48ffd60 else 0) else (if j = 735 then 0x8039546aaf61d4ff3595859816c159ffd5e else 0))))) else (if j < 752 then (if j < 739 then (if j < 738 then (if j = 737 then 0x8039d396717c949f31a582d8a6a96bffd55 else 0) else (if j = 738 then 0x803ad37ac55a96df2dbd84d846e54cffd60 else 0)) else (if j < 740 then (if j = 739 then 0x8039c54ab75298ded16d839876b541ffd7a else 0) else (if j = 740 then 0x803a652f1f2fda2eed7d8957d6f52fffd6d else 0))) else (if j < 756 then (if j < 754 then (if j = 752 then 0x80001522645f63d92e506a27354a21a31e4 else 0) else (if j = 754 then 0x800014269d6122f9da3467a814fa28a55e3 else 0)) else (if j < 761 then (if j = 756 then 0x80001472974e6209ee7c666844fe22aa1d7 else 0) else (if j < 762 then (if j = 761 then 0x8000152ea06763a991de676805522a9e9e8 else 0) else (if j = 762 then 0x80001482a658212a5a3463a7b5023ea61dd else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 666 oHint uHint (666+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 666 oHint uHint (666+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 666 oHint uHint (666+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 666 oHint uHint (666+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 666 oHint uHint (666+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 666 oHint uHint (666+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 666 oHint uHint (666+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 666 oHint uHint (666+k)) 112 5 := by
  decide +kernel


theorem checked : Rows 666 667 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112)))

end Row666

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
