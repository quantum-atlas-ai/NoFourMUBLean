import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row709

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 773 then (if j < 766 then (if j = 750 then 0x802ebffc12556039523f869b87f972b95d0 else 0) else (if j = 766 then 0x8000148a974a65ba86234b25d5965f92271 else 0)) else (if j < 774 then (if j = 773 then 0x803cd4264d7cd3eff18671d867219dffd58 else 0) else (if j < 779 then (if j = 774 then 0x803ca2fe0d9355fffd9172d9b6f1b2fe13d else 0) else (if j = 779 then 0x8000142ab35b272a8dc248e5b59e5a8fe86 else 0))))

private theorem pass000 :
    segment (fun k => checkPair 709 oHint uHint (709+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 709 oHint uHint (709+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 709 oHint uHint (709+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 709 oHint uHint (709+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 709 oHint uHint (709+k)) 64 10 := by
  decide +kernel


theorem checked : Rows 709 710 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064)))

end Row709

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
