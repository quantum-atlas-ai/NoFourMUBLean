import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row639

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 766 then (if j < 692 then (if j < 671 then (if j = 670 then 0x80001af695855681eeada370a422466c579 else 0) else (if j = 671 then 0x800018aa935f66c34285a2b0944e406917c else 0)) else (if j < 750 then (if j = 692 then 0x803d74e9b3a3546fa9597c1ac5b990ffd73 else 0) else (if j = 750 then 0x802e3ffc195460093a498da0d679edb9944 else 0))) else (if j < 774 then (if j < 773 then (if j = 766 then 0x800013bea93c668b563a4fad325f0f9bde0 else 0) else (if j = 773 then 0x803eb32e5292d25ffd7f76e0442e9dfd889 else 0)) else (if j < 779 then (if j = 774 then 0x803eb22e14a6548ffd8c7620b436a3fac86 else 0) else (if j = 779 then 0x80001362c24da79b5de14e2ce26f069b1f3 else 0))))

private theorem pass000 :
    segment (fun k => checkPair 639 oHint uHint (639+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 639 oHint uHint (639+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 639 oHint uHint (639+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 639 oHint uHint (639+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 639 oHint uHint (639+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 639 oHint uHint (639+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 639 oHint uHint (639+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 639 oHint uHint (639+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 639 oHint uHint (639+k)) 128 16 := by
  decide +kernel


theorem checked : Rows 639 640 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128))))

end Row639

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
