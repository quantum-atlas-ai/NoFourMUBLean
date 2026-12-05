import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row679

private def oHint (j : Nat) : Nat := (if j < 747 then (if j < 706 then (if j = 701 then 0x3fd59e10a26f332006ebb457951f49232bd else 0) else (if j = 706 then 0x4255fdf1573eb37006f8b857953720216d5 else 0)) else (if j < 748 then (if j = 747 then 0x43d7aa5aeb0070d28acec355658ef11bef0 else 0) else (if j = 748 then 0x3a1878f38d0071c1a6b2d553c4a2fe0ff22 else 0)))

private def uHint (j : Nat) : Nat := (if j = 710 then 0x800017fe1c784e081b11bf2a10ba147b237 else 0)

private theorem pass000 :
    segment (fun k => checkPair 679 oHint uHint (679+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 679 oHint uHint (679+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 679 oHint uHint (679+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 679 oHint uHint (679+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 679 oHint uHint (679+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 679 oHint uHint (679+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 679 oHint uHint (679+k)) 96 8 := by
  decide +kernel


theorem checked : Rows 679 680 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096)))

end Row679

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
