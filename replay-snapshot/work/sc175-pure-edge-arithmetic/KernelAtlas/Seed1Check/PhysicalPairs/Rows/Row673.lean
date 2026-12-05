import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row673

private def oHint (j : Nat) : Nat := (if j < 746 then (if j < 706 then (if j = 701 then 0x44913e8c337a76b006d6b096775b710ae89 else 0) else (if j = 706 then 0x48922e80fc4436f006e3b456e7773d09aa4 else 0)) else (if j < 747 then (if j = 746 then 0x3bd7aa1ac71a7071a6dec6d745cef60071e else 0) else (if j < 748 then (if j = 747 then 0x4a150aceb2007302b6bdbd163766f908acd else 0) else (if j = 748 then 0x42d649ab4500b371fa9bc9d4e6c6f7006fb else 0))))

private def uHint (j : Nat) : Nat := (if j = 710 then 0x800018421d78ccd7e31fc7aa00fe1a6f231 else 0)

private theorem pass000 :
    segment (fun k => checkPair 673 oHint uHint (673+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 673 oHint uHint (673+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 673 oHint uHint (673+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 673 oHint uHint (673+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 673 oHint uHint (673+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 673 oHint uHint (673+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 673 oHint uHint (673+k)) 96 14 := by
  decide +kernel


theorem checked : Rows 673 674 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096)))

end Row673

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
