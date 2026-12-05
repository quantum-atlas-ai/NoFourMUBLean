import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row692

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 767 then (if j < 709 then (if j = 708 then 0x803ff731458446efba903b200a455ffb132 else 0) else (if j = 709 then 0x803f366122840d1f6e953ae219f93fffd32 else 0)) else (if j < 781 then (if j = 767 then 0x80001975665d27887237b9d1a6f20883a2d else 0) else (if j < 782 then (if j = 781 then 0x80001a691766e448f235c190a6ddf987a20 else 0) else (if j = 782 then 0x80001a6cff7866e8360cc450b6c5f88721c else 0))))

private theorem pass000 :
    segment (fun k => checkPair 692 oHint uHint (692+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 692 oHint uHint (692+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 692 oHint uHint (692+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 692 oHint uHint (692+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 692 oHint uHint (692+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 692 oHint uHint (692+k)) 80 11 := by
  decide +kernel


theorem checked : Rows 692 693 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080)))

end Row692

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
