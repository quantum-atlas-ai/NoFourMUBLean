import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row658

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 771 then (if j < 766 then (if j < 712 then (if j = 711 then 0x800015acf5e6e365c6577d91a8d99b936d4 else 0) else (if j = 712 then 0x800015c513dfa53596407a9278f5b191ebc else 0)) else (if j < 767 then (if j = 766 then 0x803928363a2c905cfec7531c86c0f1ffe47 else 0) else (if j = 767 then 0x8037d866382f91aca6b253dc76b8eeffe49 else 0))) else (if j < 779 then (if j < 778 then (if j = 771 then 0x800014e96bd82455be43775408bdc0912b1 else 0) else (if j = 778 then 0x8037c8024230915ca2c2555c76ccf9ffe34 else 0)) else (if j < 781 then (if j = 779 then 0x8039a8be4538cd6ca2af539d164cfeffe4b else 0) else (if j = 781 then 0x8038f8ae433a8e8cbe94521e0668feffe3c else 0))))

private theorem pass000 :
    segment (fun k => checkPair 658 oHint uHint (658+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 658 oHint uHint (658+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 658 oHint uHint (658+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 658 oHint uHint (658+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 658 oHint uHint (658+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 658 oHint uHint (658+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 658 oHint uHint (658+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 658 oHint uHint (658+k)) 112 13 := by
  decide +kernel


theorem checked : Rows 658 659 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112)))

end Row658

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
