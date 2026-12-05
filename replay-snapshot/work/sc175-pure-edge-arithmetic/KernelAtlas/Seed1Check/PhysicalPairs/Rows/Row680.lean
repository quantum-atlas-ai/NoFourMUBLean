import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row680

private def oHint (j : Nat) : Nat := (if j < 745 then (if j < 704 then (if j < 701 then (if j = 694 then 0x3c55cd3c8d8eb20006cdb99f22f3721aab3 else 0) else (if j = 701 then 0x3e97eef05c77b0000708aba6427b2e21abd else 0)) else (if j < 706 then (if j = 704 then 0x3d183cf13a5eb0700709c5a0e25b23156ec else 0) else (if j = 706 then 0x40d91efd07462f600728b2a6d262f1206dd else 0))) else (if j < 747 then (if j < 746 then (if j = 745 then 0x30d8dcb1d726b000574ed163114b1e00737 else 0) else (if j = 746 then 0x2e1ca90f40156bf15b16dfe0b0f6de0076e else 0)) else (if j < 748 then (if j = 747 then 0x40da9b3ac2006d5282f7c9203326c71430e else 0) else (if j = 748 then 0x385b38abab006e320ec6e71be262d502744 else 0))))

private def uHint (j : Nat) : Nat := (if j = 710 then 0x800437ca257bcdd7cf1db72eb006157fa26 else 0)

private theorem pass000 :
    segment (fun k => checkPair 680 oHint uHint (680+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 680 oHint uHint (680+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 680 oHint uHint (680+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 680 oHint uHint (680+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 680 oHint uHint (680+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 680 oHint uHint (680+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 680 oHint uHint (680+k)) 96 7 := by
  decide +kernel


theorem checked : Rows 680 681 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096)))

end Row680

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
