import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row718

private def oHint (j : Nat) : Nat := (if j < 747 then (if j < 746 then (if j = 745 then 0x3de10ba1ef3ce7e20f36a8f09006ab366e0 else 0) else (if j = 746 then 0x3c6298cee834a5f2c707b66d20068d33f05 else 0)) else (if j < 748 then (if j = 747 then 0x3a21be5dcf11a7f18b6f943710067e3aaea else 0) else (if j = 748 then 0x3c21bab2ad20e8320f1fb36f50068d33af3 else 0)))

private def uHint (_ : Nat) : Nat := 0

private theorem pass000 :
    segment (fun k => checkPair 718 oHint uHint (718+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 718 oHint uHint (718+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 718 oHint uHint (718+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 718 oHint uHint (718+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 718 oHint uHint (718+k)) 64 1 := by
  decide +kernel


theorem checked : Rows 718 719 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064)))

end Row718

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
