import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row594

private def oHint (j : Nat) : Nat := (if j < 749 then (if j = 638 then 0x8072e3d30544bff7fceb44f5e616fb499e7 else 0) else (if j < 750 then (if j = 749 then 0x4b9dc8fb88086246aa4f831e785cacffd44 else 0) else (if j = 750 then 0x54de252fff341fc7a2067b20e880e9f691e else 0)))

private def uHint (j : Nat) : Nat := (if j < 635 then (if j < 625 then (if j < 622 then (if j = 620 then 0x800015fe598e501b6a164e651884bbc1a94 else 0) else (if j < 624 then (if j = 622 then 0x80001556228a920c9a164c2498688fd3690 else 0) else (if j = 624 then 0x8000156a3a890e3d1e1e4765386081d669c else 0))) else (if j < 629 then (if j < 627 then (if j = 625 then 0x800014de0784521d56364a24883483dae96 else 0) else (if j = 627 then 0x800015861d958d9d79f04664c8a47bd9e90 else 0)) else (if j < 633 then (if j = 629 then 0x800014adf78e0ebe82154364b86456e8697 else 0) else (if j = 633 then 0x8000119bbc705ae9ede95fa308820b6f26a else 0)))) else (if j < 691 then (if j < 689 then (if j < 644 then (if j = 635 then 0x80001337975ddd7949f365620856166ca6d else 0) else (if j = 644 then 0x8000194d319a0e47ff2e87d6589d03d2209 else 0)) else (if j < 690 then (if j = 689 then 0x8000134f99751959d1af5ee2888a046f27a else 0) else (if j = 690 then 0x800011935f949a0a21be5e6258ba116e26c else 0))) else (if j < 696 then (if j < 692 then (if j = 691 then 0x80001193e36c58b9cdff5f2218a5fb7067e else 0) else (if j = 692 then 0x800012d34e91958a75be5e2138d1ea72e8d else 0)) else (if j < 697 then (if j = 696 then 0x800012cf48859b4969de63a158960c6ae82 else 0) else (if j = 697 then 0x8000146f4965d7f9d6096a604885e1666b7 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 594 oHint uHint (594+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 594 oHint uHint (594+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 594 oHint uHint (594+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 594 oHint uHint (594+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 594 oHint uHint (594+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 594 oHint uHint (594+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 594 oHint uHint (594+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 594 oHint uHint (594+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 594 oHint uHint (594+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 594 oHint uHint (594+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 594 oHint uHint (594+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 594 oHint uHint (594+k)) 176 13 := by
  decide +kernel


theorem checked : Rows 594 595 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176))))

end Row594

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
