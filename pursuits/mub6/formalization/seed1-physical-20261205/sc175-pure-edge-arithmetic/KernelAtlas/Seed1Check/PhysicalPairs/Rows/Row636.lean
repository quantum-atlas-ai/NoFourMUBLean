import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row636

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 766 then (if j < 671 then (if j = 670 then 0x80001b029b8457321e91a9af252e016419e else 0) else (if j = 671 then 0x800018c29a5f27136e6aa86ef54a00615a2 else 0)) else (if j < 779 then (if j = 766 then 0x8000143a9944264ace34582ab41ab88d609 else 0) else (if j = 779 then 0x800013dab255276addd556ea742eae8be1d else 0)))

private theorem pass000 :
    segment (fun k => checkPair 636 oHint uHint (636+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 636 oHint uHint (636+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 636 oHint uHint (636+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 636 oHint uHint (636+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 636 oHint uHint (636+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 636 oHint uHint (636+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 636 oHint uHint (636+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 636 oHint uHint (636+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 636 oHint uHint (636+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 636 oHint uHint (636+k)) 144 3 := by
  decide +kernel


theorem checked : Rows 636 637 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144))))

end Row636

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
