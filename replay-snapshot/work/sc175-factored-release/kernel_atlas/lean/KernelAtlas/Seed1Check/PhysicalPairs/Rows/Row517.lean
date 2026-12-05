import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row517

private def oHint (j : Nat) : Nat := (if j < 750 then (if j < 639 then (if j = 638 then 0x83b1d377034b3ff7750d5074d6070d41ddd else 0) else (if j = 639 then 0x81f2433f1f44fff7ad0c53f415f32240dce else 0)) else (if j < 751 then (if j = 750 then 0x445e3927ec0060a65e31a3df57dcaadb965 else 0) else (if j = 751 then 0x4f200987d50063e622089ae027f915d5d21 else 0)))

private def uHint (j : Nat) : Nat := (if j < 690 then (if j < 688 then (if j < 644 then (if j = 635 then 0x800012d7995e1f3929f576a2382eaf4ba1c else 0) else (if j = 644 then 0x800019b1439ace57fb059956389966b11ea else 0)) else (if j < 689 then (if j = 688 then 0x800014136b6f9ee8d5aa7362583aad4ea1a else 0) else (if j = 689 then 0x800012ff9475db59a9b07162b856a54ea1d else 0))) else (if j < 696 then (if j < 692 then (if j = 690 then 0x8000114353969c09f5bf70228886b44e20d else 0) else (if j = 692 then 0x800012ab3894179a41be7021888a9052e2d else 0)) else (if j < 697 then (if j = 696 then 0x8000128740871d1939df7461a862a84ba28 else 0) else (if j = 697 then 0x8000142745665a19a6087621083e714ba6a else 0))))

private theorem pass000 :
    segment (fun k => checkPair 517 oHint uHint (517+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 517 oHint uHint (517+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 517 oHint uHint (517+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 517 oHint uHint (517+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 517 oHint uHint (517+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 517 oHint uHint (517+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 517 oHint uHint (517+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 517 oHint uHint (517+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 517 oHint uHint (517+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 517 oHint uHint (517+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 517 oHint uHint (517+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 517 oHint uHint (517+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 517 oHint uHint (517+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 517 oHint uHint (517+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 517 oHint uHint (517+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 517 oHint uHint (517+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 517 oHint uHint (517+k)) 256 10 := by
  decide +kernel


theorem checked : Rows 517 518 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256)))))

end Row517

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
