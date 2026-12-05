import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row675

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 710 then (if j < 690 then (if j = 689 then 0x800015eeb77e58fb65695269f88d9cb6d6c else 0) else (if j < 692 then (if j = 690 then 0x800014f27195990b818850eaa8719fb7969 else 0) else (if j = 692 then 0x80001642499cd4eb91804e6b98419dbb165 else 0))) else (if j < 754 then (if j = 710 then 0x80001816107510483afab3e752aa0a76a30 else 0) else (if j < 756 then (if j = 754 then 0x80001801cf68660901efa658659a76825ff else 0) else (if j = 756 then 0x80001845d74a6688d2519d98b5ba7a83e0a else 0))))

private theorem pass000 :
    segment (fun k => checkPair 675 oHint uHint (675+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 675 oHint uHint (675+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 675 oHint uHint (675+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 675 oHint uHint (675+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 675 oHint uHint (675+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 675 oHint uHint (675+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 675 oHint uHint (675+k)) 96 12 := by
  decide +kernel


theorem checked : Rows 675 676 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096)))

end Row675

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
