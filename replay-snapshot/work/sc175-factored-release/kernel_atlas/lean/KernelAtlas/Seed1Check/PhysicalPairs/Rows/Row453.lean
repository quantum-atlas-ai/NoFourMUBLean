import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row453

private def oHint (j : Nat) : Nat := (if j < 587 then (if j = 584 then 0x80ee230e65d0c01d4a3a2b68bade339c973 else 0) else (if j < 724 then (if j = 587 then 0x882ae4fe36bb401a470237e8b9e21a9f98c else 0) else (if j = 724 then 0x5e70821b9d5e57d9829b57daca7fe39c401 else 0)))

private def uHint (j : Nat) : Nat := (if j < 510 then (if j < 473 then (if j < 470 then (if j = 466 then 0x8000180a5455b01362756ba3a61324655dd else 0) else (if j = 470 then 0x800017b658572bb4aa766de3b64705635eb else 0)) else (if j < 488 then (if j = 473 then 0x8000174e44546f048e8168a3763738659cd else 0) else (if j < 497 then (if j = 488 then 0x8037068bff6b16f4fe0170b92616115e19d else 0) else (if j = 497 then 0x8035e6bbff675814be0272b7f64a0f65183 else 0)))) else (if j < 623 then (if j < 519 then (if j = 510 then 0x8000158d327de03f95964ba6262b0182dd8 else 0) else (if j < 619 then (if j = 519 then 0x80001c258c5a604442efb258c626905ca20 else 0) else (if j = 619 then 0x8000199a8155af3409db7ee98531f16da79 else 0))) else (if j < 670 then (if j = 623 then 0x800018c2454ef2b4960a79a89569df79a74 else 0) else (if j < 671 then (if j = 670 then 0x800019f9c76b6cb7496e9614f5aeb463eaf else 0) else (if j = 671 then 0x800018b5ce49faf75d589612d56aeb59ad5 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 453 oHint uHint (453+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 453 oHint uHint (453+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 453 oHint uHint (453+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 453 oHint uHint (453+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 453 oHint uHint (453+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 453 oHint uHint (453+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 453 oHint uHint (453+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 453 oHint uHint (453+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 453 oHint uHint (453+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 453 oHint uHint (453+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 453 oHint uHint (453+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 453 oHint uHint (453+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 453 oHint uHint (453+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 453 oHint uHint (453+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 453 oHint uHint (453+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 453 oHint uHint (453+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 453 oHint uHint (453+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 453 oHint uHint (453+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 453 oHint uHint (453+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 453 oHint uHint (453+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 453 oHint uHint (453+k)) 320 10 := by
  decide +kernel


theorem checked : Rows 453 454 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320)))))

end Row453

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
