import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row682

private def oHint (j : Nat) : Nat := (if j = 749 then 0x3a9bc733e7006ca32abbb21d8506ad18f1f else 0)

private def uHint (j : Nat) : Nat := (if j < 692 then (if j < 690 then (if j = 689 then 0x800015bacc7a194b716a53a34a2984b3590 else 0) else (if j = 690 then 0x800014b68892193b918851a3fa0d86b458d else 0)) else (if j < 710 then (if j = 692 then 0x800015fa6299152ba57e4f24b9f185b8187 else 0) else (if j = 710 then 0x800017da1871d1a85ef0a329f2f5f77ca30 else 0)))

private theorem pass000 :
    segment (fun k => checkPair 682 oHint uHint (682+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 682 oHint uHint (682+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 682 oHint uHint (682+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 682 oHint uHint (682+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 682 oHint uHint (682+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 682 oHint uHint (682+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 682 oHint uHint (682+k)) 96 5 := by
  decide +kernel


theorem checked : Rows 682 683 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096)))

end Row682

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
