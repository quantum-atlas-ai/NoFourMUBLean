import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row676

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 693 then (if j < 691 then (if j < 690 then (if j = 689 then 0x800015d6be7c58fb6d6b4c6968dd5cba1a8 else 0) else (if j = 690 then 0x800014de779498db8d8a48ea28c95dbbda7 else 0)) else (if j < 692 then (if j = 691 then 0x8000151ebf78192af5c34fe938bd61b39bc else 0) else (if j = 692 then 0x80001642479cd4bb918345ab38955dbfda2 else 0))) else (if j < 754 then (if j < 710 then (if j = 693 then 0x8000171a3f89598ac9894baa287169ba5b1 else 0) else (if j = 710 then 0x8000182e266750988afda3ec422dc47ea62 else 0)) else (if j < 755 then (if j = 754 then 0x80001805d566a508ba108fdc75a22585e56 else 0) else (if j < 756 then (if j = 755 then 0x800019616d5a63c92a4a8f1c457a1d8e24c else 0) else (if j = 756 then 0x80001849db4925988674875ce5be2686a64 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 676 oHint uHint (676+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 676 oHint uHint (676+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 676 oHint uHint (676+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 676 oHint uHint (676+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 676 oHint uHint (676+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 676 oHint uHint (676+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 676 oHint uHint (676+k)) 96 11 := by
  decide +kernel


theorem checked : Rows 676 677 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096)))

end Row676

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
