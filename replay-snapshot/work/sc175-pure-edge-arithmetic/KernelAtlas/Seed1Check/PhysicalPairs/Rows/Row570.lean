import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row570

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 677 then (if j < 672 then (if j < 670 then (if j < 658 then (if j = 576 then 0x803ffa3db5835466fea46c5be60670c4190 else 0) else (if j = 658 then 0x803ff7e92b7a961b4eb5771f05be52c555b else 0)) else (if j < 671 then (if j = 670 then 0x8039a751a87619546bff738e05fe3874fcc else 0) else (if j = 671 then 0x803ce6059c5c23151bff74cac5ea3475ffe else 0))) else (if j < 674 then (if j < 673 then (if j = 672 then 0x80001603a44964a7d1765daf58223f6e198 else 0) else (if j = 673 then 0x800017bbcc3ba926a9205830f876466a186 else 0)) else (if j < 675 then (if j = 674 then 0x800015cfc758a566fd4d5a7128723d69d86 else 0) else (if j < 676 then (if j = 675 then 0x8000162f606227479135582e283e527059c else 0) else (if j = 676 then 0x800014fb6862e2b83d8f5c6d7852427299a else 0))))) else (if j < 682 then (if j < 679 then (if j < 678 then (if j = 677 then 0x80001663a04c2547656a596f989e426c588 else 0) else (if j = 678 then 0x800018db7735ea96c127552ea8a2556d98d else 0)) else (if j < 680 then (if j = 679 then 0x800016d73f54a6f7c55a576cf866547299c else 0) else (if j < 681 then (if j = 680 then 0x800017db1e4f26873d7c57ecf8b65070194 else 0) else (if j = 681 then 0x8000168b57652787013d54ae58b2546e98e else 0)))) else (if j < 713 then (if j < 684 then (if j = 682 then 0x8000153f1b786567f95f57ac386e557459f else 0) else (if j = 684 then 0x80001a429f456a46d96854eb38a662731a0 else 0)) else (if j < 714 then (if j = 713 then 0x8000191e876b28763976546b58d2627199d else 0) else (if j < 721 then (if j = 714 then 0x80001cf9f745ad26096b536a28ae63751aa else 0) else (if j = 721 then 0x80001c115181ea35dd8c53693876697a1ae else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 570 oHint uHint (570+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 570 oHint uHint (570+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 570 oHint uHint (570+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 570 oHint uHint (570+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 570 oHint uHint (570+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 570 oHint uHint (570+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 570 oHint uHint (570+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 570 oHint uHint (570+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 570 oHint uHint (570+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 570 oHint uHint (570+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 570 oHint uHint (570+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 570 oHint uHint (570+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 570 oHint uHint (570+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 570 oHint uHint (570+k)) 208 5 := by
  decide +kernel


theorem checked : Rows 570 571 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment pass112 (append_segment pass128 pass144)) (append_segment (append_segment pass160 pass176) (append_segment pass192 pass208))))

end Row570

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
