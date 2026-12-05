import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row562

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 671 then (if j < 658 then (if j = 576 then 0x803ffa09997f594696a994a4c411c0c1597 else 0) else (if j < 670 then (if j = 658 then 0x803ff7d51477da0ac6c08ae4a49dffbf964 else 0) else (if j = 670 then 0x8037e6c5997619e50bff89d15565f6723b1 else 0))) else (if j < 764 then (if j < 678 then (if j = 671 then 0x8039e5a18d632145bfff8ecf6549e7733cd else 0) else (if j = 678 then 0x800018b7d2256a16d11d6732a84df67096d else 0)) else (if j < 765 then (if j = 764 then 0x802f4da707005bd73a08a328c47d528ee34 else 0) else (if j = 765 then 0x802cce06df005f76b5fca0e70535648aa2b else 0))))

private theorem pass000 :
    segment (fun k => checkPair 562 oHint uHint (562+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 562 oHint uHint (562+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 562 oHint uHint (562+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 562 oHint uHint (562+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 562 oHint uHint (562+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 562 oHint uHint (562+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 562 oHint uHint (562+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 562 oHint uHint (562+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 562 oHint uHint (562+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 562 oHint uHint (562+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 562 oHint uHint (562+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 562 oHint uHint (562+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 562 oHint uHint (562+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 562 oHint uHint (562+k)) 208 13 := by
  decide +kernel


theorem checked : Rows 562 563 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment pass112 (append_segment pass128 pass144)) (append_segment (append_segment pass160 pass176) (append_segment pass192 pass208))))

end Row562

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
