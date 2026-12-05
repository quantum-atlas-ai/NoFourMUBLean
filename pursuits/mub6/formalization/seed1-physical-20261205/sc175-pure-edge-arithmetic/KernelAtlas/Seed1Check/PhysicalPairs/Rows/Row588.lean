import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row588

private def oHint (j : Nat) : Nat := (if j < 747 then (if j = 706 then 0x649e8ffc7962a0b4b6c8af1777c4e568351 else 0) else (if j < 748 then (if j = 747 then 0x67ddcffca654e0253abaab5817c50661f4f else 0) else (if j = 748 then 0x609dcffd073a628486cbac98a7c4d07871c else 0)))

private def uHint (j : Nat) : Nat := (if j < 643 then (if j < 629 then (if j < 627 then (if j = 624 then 0x8000156a518f8dcc961343a8b8b0bddee03 else 0) else (if j = 627 then 0x8000158e329d8d1d09dd422848f8ade39fc else 0)) else (if j < 633 then (if j = 629 then 0x8000149e03958e8e260640a858b890efdfc else 0) else (if j < 642 then (if j = 633 then 0x8000118f98799e6a15ab3eacc8bf13ba811 else 0) else (if j = 642 then 0x800138d12c8d11f87f2578dad89c72ffdd5 else 0)))) else (if j < 690 then (if j < 644 then (if j = 643 then 0x8000c8d1178fd198973078da98a074ffdd6 else 0) else (if j = 644 then 0x8001693123944e5837477b99c8b869ffdde else 0)) else (if j < 708 then (if j = 690 then 0x8000114f60949dea59823bac68eb0ac0c07 else 0) else (if j < 709 then (if j = 708 then 0x800018d13a978ca833577d58d8b86ff85fe else 0) else (if j = 709 then 0x8000c7ad0c9311a8677e78da188855ffe03 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 588 oHint uHint (588+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 588 oHint uHint (588+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 588 oHint uHint (588+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 588 oHint uHint (588+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 588 oHint uHint (588+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 588 oHint uHint (588+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 588 oHint uHint (588+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 588 oHint uHint (588+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 588 oHint uHint (588+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 588 oHint uHint (588+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 588 oHint uHint (588+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 588 oHint uHint (588+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 588 oHint uHint (588+k)) 192 3 := by
  decide +kernel


theorem checked : Rows 588 589 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192))))

end Row588

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
