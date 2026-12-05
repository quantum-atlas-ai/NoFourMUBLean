import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row635

private def oHint (j : Nat) : Nat := (if j < 713 then (if j < 654 then (if j = 649 then 0x83afd9b2226617d17bff8245fe6ebd641b9 else 0) else (if j = 654 then 0x816e28ca1e6c11839fff778a4d72a66ddce else 0)) else (if j < 714 then (if j = 713 then 0xd6576bf6650dffb04e80d282ba972a006c5 else 0) else (if j < 723 then (if j = 714 then 0xbdd79ae2bc007b03c606b7481b6ae920269 else 0) else (if j = 723 then 0xc8608a1b1b0074c2ee72c2cda8dac3112e3 else 0))))

private def uHint (j : Nat) : Nat := (if j < 767 then (if j < 671 then (if j = 670 then 0x800019ee686a59b6e221c4a2f369db6be5d else 0) else (if j = 671 then 0x800018de765124b7a1dec021f36de26e66d else 0)) else (if j < 781 then (if j = 767 then 0x800018fd635c69785e42b39266465c7aa34 else 0) else (if j < 782 then (if j = 781 then 0x800019f91166a648de3dbb5106564b7f623 else 0) else (if j = 782 then 0x80001a00f67868f81e14c0d046524b7e61f else 0))))

private theorem pass000 :
    segment (fun k => checkPair 635 oHint uHint (635+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 635 oHint uHint (635+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 635 oHint uHint (635+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 635 oHint uHint (635+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 635 oHint uHint (635+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 635 oHint uHint (635+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 635 oHint uHint (635+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 635 oHint uHint (635+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 635 oHint uHint (635+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 635 oHint uHint (635+k)) 144 4 := by
  decide +kernel


theorem checked : Rows 635 636 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144))))

end Row635

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
