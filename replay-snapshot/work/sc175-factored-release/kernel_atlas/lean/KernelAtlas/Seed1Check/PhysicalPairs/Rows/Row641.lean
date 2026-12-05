import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row641

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 703 then (if j < 690 then (if j < 689 then (if j = 670 then 0x80001aae8f8298a30a68a0eba5d1ef6e5b6 else 0) else (if j = 689 then 0x803d638e807f579ffd257353979d0df9e26 else 0)) else (if j < 692 then (if j = 690 then 0x803e227e209b185ffd4d775457810df9a15 else 0) else (if j < 695 then (if j = 692 then 0x803f3439f1a0939ffd447514075929fe600 else 0) else (if j = 695 then 0x803eb5a134b9154fb1417a94e72529ffde6 else 0)))) else (if j < 773 then (if j < 750 then (if j = 703 then 0x803f079844c695fed9a77e16b70147ffda8 else 0) else (if j < 766 then (if j = 750 then 0x802e8ffc1a53e01942458c5d177da9ba584 else 0) else (if j = 766 then 0x800014469844e5dae62f512794929c9b21e else 0))) else (if j < 774 then (if j = 773 then 0x803d83c25086132fe58779da863e04ffce9 else 0) else (if j < 779 then (if j = 774 then 0x803da29e119b554ffd9279db961a12fe4d7 else 0) else (if j = 779 then 0x800013e6b355e71aedd04f27649a9799632 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 641 oHint uHint (641+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 641 oHint uHint (641+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 641 oHint uHint (641+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 641 oHint uHint (641+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 641 oHint uHint (641+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 641 oHint uHint (641+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 641 oHint uHint (641+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 641 oHint uHint (641+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 641 oHint uHint (641+k)) 128 14 := by
  decide +kernel


theorem checked : Rows 641 642 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128))))

end Row641

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
