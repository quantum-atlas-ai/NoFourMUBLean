import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row573

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 680 then (if j < 658 then (if j = 576 then 0x803ff9fdae7857071eb783a60699f7b192f else 0) else (if j < 678 then (if j = 658 then 0x803ff7d11f7416db1ee180e645f21cb5d27 else 0) else (if j = 678 then 0x800018bbdf256a168d2068743951fe63939 else 0))) else (if j < 684 then (if j = 680 then 0x800017877a4265e72d7668f229620266945 else 0) else (if j < 713 then (if j = 684 then 0x80001a37033369d6b16267f059521168952 else 0) else (if j = 713 then 0x800018dad761e7f60d706630697e1567d4e else 0))))

private theorem pass000 :
    segment (fun k => checkPair 573 oHint uHint (573+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 573 oHint uHint (573+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 573 oHint uHint (573+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 573 oHint uHint (573+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 573 oHint uHint (573+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 573 oHint uHint (573+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 573 oHint uHint (573+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 573 oHint uHint (573+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 573 oHint uHint (573+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 573 oHint uHint (573+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 573 oHint uHint (573+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 573 oHint uHint (573+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 573 oHint uHint (573+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 573 oHint uHint (573+k)) 208 2 := by
  decide +kernel


theorem checked : Rows 573 574 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment pass112 (append_segment pass128 pass144)) (append_segment (append_segment pass160 pass176) (append_segment pass192 pass208))))

end Row573

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
