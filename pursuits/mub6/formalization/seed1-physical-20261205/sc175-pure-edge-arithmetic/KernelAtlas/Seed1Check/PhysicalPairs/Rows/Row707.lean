import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row707

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 779 then (if j = 766 then 0x8000148a9847a5fa8a265068e5568488a3c else 0) else (if j = 779 then 0x80001432b258a73a99c64ee8b56a7b86a51 else 0))

private theorem pass000 :
    segment (fun k => checkPair 707 oHint uHint (707+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 707 oHint uHint (707+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 707 oHint uHint (707+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 707 oHint uHint (707+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 707 oHint uHint (707+k)) 64 12 := by
  decide +kernel


theorem checked : Rows 707 708 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064)))

end Row707

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
