import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row600

private def oHint (j : Nat) : Nat := (if j = 710 then 0x9b6dd2e9fba82d746eb2035a6a53ff745e9 else 0)

private def uHint (j : Nat) : Nat := (if j < 670 then (if j = 658 then 0x800016f1c397d04b3e4b69a639d958a29aa else 0) else (if j < 671 then (if j = 670 then 0x803ff865ce69d3c613af25a37842b05f6ee else 0) else (if j = 671 then 0x803ff76def515d871b532c2518c2975c2c4 else 0)))

private theorem pass000 :
    segment (fun k => checkPair 600 oHint uHint (600+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 600 oHint uHint (600+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 600 oHint uHint (600+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 600 oHint uHint (600+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 600 oHint uHint (600+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 600 oHint uHint (600+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 600 oHint uHint (600+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 600 oHint uHint (600+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 600 oHint uHint (600+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 600 oHint uHint (600+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 600 oHint uHint (600+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 600 oHint uHint (600+k)) 176 7 := by
  decide +kernel


theorem checked : Rows 600 601 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176))))

end Row600

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
