import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row689

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 767 then (if j < 709 then (if j = 708 then 0x803f07093c88051faeae2c69383593ffd16 else 0) else (if j = 709 then 0x803db6451b884b9f32b3312ad7cd7dffd17 else 0)) else (if j < 781 then (if j = 767 then 0x800019455c60a8088a30b894b69e3081df4 else 0) else (if j < 782 then (if j = 781 then 0x80001a25106a6549062ac09376a221861e3 else 0) else (if j = 782 then 0x80001a2cf879e7886207c493269622855e0 else 0))))

private theorem pass000 :
    segment (fun k => checkPair 689 oHint uHint (689+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 689 oHint uHint (689+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 689 oHint uHint (689+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 689 oHint uHint (689+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 689 oHint uHint (689+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 689 oHint uHint (689+k)) 80 14 := by
  decide +kernel


theorem checked : Rows 689 690 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080)))

end Row689

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
