import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row696

private def oHint (j : Nat) : Nat := (if j < 718 then (if j < 714 then (if j = 713 then 0xca18bcc2431179b0c69ec38f989ef1006e7 else 0) else (if j = 714 then 0xb618ebb69e0076e3d62ab11109cabf1c292 else 0)) else (if j < 723 then (if j = 718 then 0xc15ccb3e9c007353769cb9d45836b30eade else 0) else (if j = 723 then 0xc2e0aa6b110071733288b996479a9f0e2fd else 0)))

private def uHint (_ : Nat) : Nat := 0

private theorem pass000 :
    segment (fun k => checkPair 696 oHint uHint (696+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 696 oHint uHint (696+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 696 oHint uHint (696+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 696 oHint uHint (696+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 696 oHint uHint (696+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 696 oHint uHint (696+k)) 80 7 := by
  decide +kernel


theorem checked : Rows 696 697 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080)))

end Row696

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
