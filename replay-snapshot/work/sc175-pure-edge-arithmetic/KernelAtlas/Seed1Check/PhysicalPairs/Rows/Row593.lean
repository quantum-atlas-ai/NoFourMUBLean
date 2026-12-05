import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row593

private def oHint (j : Nat) : Nat := (if j = 747 then 0x695e1ffca953a09552afa7d8d7c53e5474f else 0)

private def uHint (j : Nat) : Nat := (if j = 644 then 0x8000191d2b968ea8133e8616192849f1e28 else 0)

private theorem pass000 :
    segment (fun k => checkPair 593 oHint uHint (593+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 593 oHint uHint (593+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 593 oHint uHint (593+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 593 oHint uHint (593+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 593 oHint uHint (593+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 593 oHint uHint (593+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 593 oHint uHint (593+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 593 oHint uHint (593+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 593 oHint uHint (593+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 593 oHint uHint (593+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 593 oHint uHint (593+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 593 oHint uHint (593+k)) 176 14 := by
  decide +kernel


theorem checked : Rows 593 594 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176))))

end Row593

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
