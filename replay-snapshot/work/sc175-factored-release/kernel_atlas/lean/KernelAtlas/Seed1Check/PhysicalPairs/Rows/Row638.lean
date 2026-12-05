import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row638

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 766 then (if j < 692 then (if j < 671 then (if j = 670 then 0x80001b369889158116d0af33d3ee4669535 else 0) else (if j = 671 then 0x80001886985c2842aaa3adb3940e3f6613f else 0)) else (if j < 750 then (if j = 692 then 0x803bf5198fa615ff316b82dd45a984ffd43 else 0) else (if j = 750 then 0x802d0ffc1d54a0b8da519061b6a1e6b5d38 else 0))) else (if j < 774 then (if j < 773 then (if j = 766 then 0x800013daa63c25cb3e495d2e02ceec9b1aa else 0) else (if j = 773 then 0x803eb302608ed2afe58e7ce0e4728fffc5d else 0)) else (if j < 779 then (if j = 774 then 0x803f21ea1ea3d4affd9b7ae1047699fe45b else 0) else (if j = 779 then 0x8000137ec04e26db49eb5bedd2d6e59a1bb else 0))))

private theorem pass000 :
    segment (fun k => checkPair 638 oHint uHint (638+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 638 oHint uHint (638+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 638 oHint uHint (638+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 638 oHint uHint (638+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 638 oHint uHint (638+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 638 oHint uHint (638+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 638 oHint uHint (638+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 638 oHint uHint (638+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 638 oHint uHint (638+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 638 oHint uHint (638+k)) 144 1 := by
  decide +kernel


theorem checked : Rows 638 639 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144))))

end Row638

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
