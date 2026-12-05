import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row691

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 781 then (if j = 767 then 0x800018f17b5ca7b85e46a09906c61c76646 else 0) else (if j < 782 then (if j = 781 then 0x800019d5316664f8ce40a817d6ce0c7b236 else 0) else (if j = 782 then 0x800019dd1776a758221aacd746c20c7ae30 else 0)))

private theorem pass000 :
    segment (fun k => checkPair 691 oHint uHint (691+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 691 oHint uHint (691+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 691 oHint uHint (691+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 691 oHint uHint (691+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 691 oHint uHint (691+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 691 oHint uHint (691+k)) 80 12 := by
  decide +kernel


theorem checked : Rows 691 692 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080)))

end Row691

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
