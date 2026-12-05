import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row541

private def oHint (j : Nat) : Nat := (if j < 603 then (if j < 601 then (if j < 600 then (if j = 599 then 0x3a15f005ef9ef8b52a9889ee49a195072dc else 0) else (if j = 600 then 0x4596a00616a0f475aa918bad197d9a192a3 else 0)) else (if j < 602 then (if j = 601 then 0x3b1260a5ada3fa5496a5816d3a19c8006da else 0) else (if j = 602 then 0x4251b005eeac3a7466798828bab1c504ad1 else 0))) else (if j < 605 then (if j < 604 then (if j = 603 then 0x484fb0799cb17b74b6747ce7eb2206006c0 else 0) else (if j = 604 then 0x3d90520d87a47b334ab27e6a9ac9c0006ed else 0)) else (if j < 606 then (if j = 605 then 0x430f5035b2b07b042299806a7ac9eb006b9 else 0) else (if j < 607 then (if j = 606 then 0x3ed050b989ab3af3eec27f2d3aa5c2006c6 else 0) else (if j = 607 then 0x4d4c329d6dae7bc35a7672e59bd627006c0 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 658 then (if j < 639 then (if j < 638 then (if j = 636 then 0x803845d54f7b18570fff8b8775ca1782fc4 else 0) else (if j = 638 then 0x803a767966669647fbf98b8485b610837ff else 0)) else (if j < 640 then (if j = 639 then 0x803ab5e9426799b80bff8bc535c61382fed else 0) else (if j < 645 then (if j = 640 then 0x8038c671446dd4c85fff8688a5b6147f3dc else 0) else (if j = 645 then 0x8039a6b9566dd5e783ff888715d21381bdd else 0)))) else (if j < 707 then (if j < 671 then (if j = 658 then 0x80001685a5a2070d8e58a155ca154261ed2 else 0) else (if j = 671 then 0x803ff36a9c68f2f87998d5a1b6389a9c9f7 else 0)) else (if j < 710 then (if j = 707 then 0x8035c5116d87d7b6bbff8cca85d21781b90 else 0) else (if j < 738 then (if j = 710 then 0x80370591957817b697ff860f65ea117cf72 else 0) else (if j = 738 then 0x803cdd57110053789649cae1722d269baa9 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 541 oHint uHint (541+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 541 oHint uHint (541+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 541 oHint uHint (541+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 541 oHint uHint (541+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 541 oHint uHint (541+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 541 oHint uHint (541+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 541 oHint uHint (541+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 541 oHint uHint (541+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 541 oHint uHint (541+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 541 oHint uHint (541+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 541 oHint uHint (541+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 541 oHint uHint (541+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 541 oHint uHint (541+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 541 oHint uHint (541+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 541 oHint uHint (541+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 541 oHint uHint (541+k)) 240 2 := by
  decide +kernel


theorem checked : Rows 541 542 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 pass240))))

end Row541

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
