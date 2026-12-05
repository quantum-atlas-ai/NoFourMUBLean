import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row539

private def oHint (j : Nat) : Nat := (if j < 603 then (if j < 601 then (if j < 600 then (if j = 599 then 0x4196500e00a2b6f5a27793ad3a6da90069c else 0) else (if j = 600 then 0x4b56a00620a473860a7393abfa49b01126e else 0)) else (if j < 602 then (if j = 601 then 0x4613a0fdc7a6b705427a8c2b7ac1dc0068e else 0) else (if j = 602 then 0x4a529015fdaf7824fa5b9167db4dda00692 else 0))) else (if j < 605 then (if j < 604 then (if j = 603 then 0x511150b5b7b2f8254a5886e71b86150067f else 0) else (if j = 604 then 0x4891c219a5a7b82426858968fb5dd8006a0 else 0)) else (if j < 606 then (if j = 605 then 0x4d50f091c9b23794e2728ae90b5a0000671 else 0) else (if j < 607 then (if j = 606 then 0x4a51c105a8acf7d4b69089eb0b51de0067a else 0) else (if j = 607 then 0x558e228589b1b8a4165a7de4ac263800680 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 658 then (if j = 639 then 0x803975dd476559f827ff9888060dd379bdf else 0) else (if j < 671 then (if j = 658 then 0x8000168da4a6068da24aa5561a25305e6d7 else 0) else (if j = 671 then 0x803ff3369d69b4189d85daa446f47e929cf else 0)))

private theorem pass000 :
    segment (fun k => checkPair 539 oHint uHint (539+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 539 oHint uHint (539+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 539 oHint uHint (539+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 539 oHint uHint (539+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 539 oHint uHint (539+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 539 oHint uHint (539+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 539 oHint uHint (539+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 539 oHint uHint (539+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 539 oHint uHint (539+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 539 oHint uHint (539+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 539 oHint uHint (539+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 539 oHint uHint (539+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 539 oHint uHint (539+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 539 oHint uHint (539+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 539 oHint uHint (539+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 539 oHint uHint (539+k)) 240 4 := by
  decide +kernel


theorem checked : Rows 539 540 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 pass240))))

end Row539

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
