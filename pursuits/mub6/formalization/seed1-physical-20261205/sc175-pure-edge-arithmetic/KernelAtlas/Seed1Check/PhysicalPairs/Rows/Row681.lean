import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row681

private def oHint (j : Nat) : Nat := (if j < 746 then (if j < 706 then (if j = 701 then 0x3b18cf007468b1200717ada1a4c7300cec0 else 0) else (if j < 745 then (if j = 706 then 0x3d598efd263730c0072fafe2d4c2fd0cad8 else 0) else (if j = 745 then 0x375a6c65e2256f014b30bd20845f0000709 else 0))) else (if j < 747 then (if j = 746 then 0x329d49df0013ec11c70cc360e3a6d10073f else 0) else (if j < 748 then (if j = 747 then 0x435b6b72a7006d22e2eeb4a0454ebd11eea else 0) else (if j = 748 then 0x3b1c09e346006e5226d3c61ed492ca04b12 else 0))))

private def uHint (j : Nat) : Nat := (if j = 710 then 0x800017c21f7a4e47ef1db12da1721d7720f else 0)

private theorem pass000 :
    segment (fun k => checkPair 681 oHint uHint (681+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 681 oHint uHint (681+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 681 oHint uHint (681+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 681 oHint uHint (681+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 681 oHint uHint (681+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 681 oHint uHint (681+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 681 oHint uHint (681+k)) 96 6 := by
  decide +kernel


theorem checked : Rows 681 682 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096)))

end Row681

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
