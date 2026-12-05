import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row697

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 781 then (if j = 767 then 0x8000195d595fa7f84a44bc5325a62283a41 else 0) else (if j < 782 then (if j = 781 then 0x80001a251168a578ce3ac511b5b21188233 else 0) else (if j = 782 then 0x80001a30f976a7883e1bc99135a6118722f else 0)))

private theorem pass000 :
    segment (fun k => checkPair 697 oHint uHint (697+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 697 oHint uHint (697+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 697 oHint uHint (697+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 697 oHint uHint (697+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 697 oHint uHint (697+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 697 oHint uHint (697+k)) 80 6 := by
  decide +kernel


theorem checked : Rows 697 698 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080)))

end Row697

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
