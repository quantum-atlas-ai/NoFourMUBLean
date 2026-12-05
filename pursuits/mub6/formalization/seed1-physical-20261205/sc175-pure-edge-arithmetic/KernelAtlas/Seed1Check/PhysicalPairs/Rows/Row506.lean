import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row506

private def oHint (j : Nat) : Nat := (if j = 519 then 0x4e97fb61444a6d8007e6a2d2d4a2f53cb17 else 0)

private def uHint (j : Nat) : Nat := (if j < 586 then (if j < 555 then (if j < 538 then (if j < 521 then (if j = 520 then 0x8000184ee67e555a652973f047ed867c9b9 else 0) else (if j < 528 then (if j = 521 then 0x8000185a9881984a453e74aea7e188809c1 else 0) else (if j = 528 then 0x80001a067b6d5759758875b00749a1779d2 else 0))) else (if j < 542 then (if j < 541 then (if j = 538 then 0x80001889df5be628e9f38e59252a828ca34 else 0) else (if j = 541 then 0x800018319f64a70902118c1a5552698c23a else 0)) else (if j < 554 then (if j = 542 then 0x800017cdfb6aa8d881b88eda04c29a8aa2d else 0) else (if j = 554 then 0x800018664b57a5396d8d9158749ea690a23 else 0)))) else (if j < 559 then (if j < 556 then (if j = 555 then 0x8000180e7c672538f1529299045ab38fa1e else 0) else (if j < 558 then (if j = 556 then 0x800017edff5728c971be8dd974c2a08da29 else 0) else (if j = 558 then 0x80001772446ea79895838f5a0482a98c626 else 0))) else (if j < 561 then (if j < 560 then (if j = 559 then 0x800017021b63e7b945c58a9a44ce988d631 else 0) else (if j = 560 then 0x800017ae6f566739c1678f18f452bc91e1e else 0)) else (if j < 585 then (if j = 561 then 0x800018160d5fa63971af8e99a4c69090628 else 0) else (if j = 585 then 0x800765066d9d0edffced7128585db38c9ce else 0))))) else (if j < 712 then (if j < 599 then (if j < 588 then (if j = 586 then 0x8007d5d26b994eaffccf7467e84da08c9de else 0) else (if j < 593 then (if j = 588 then 0x800a25da6093cd3ffd0577e778299a8a5ed else 0) else (if j = 593 then 0x8008c616479c4bfffcff74a7d871978cddd else 0))) else (if j < 658 then (if j < 602 then (if j = 599 then 0x80001a9a87771339a16674b07741957b9cc else 0) else (if j = 602 then 0x80001a728574d399199774b02741a4781ce else 0)) else (if j < 711 then (if j = 658 then 0x803d05f92d9346cffe98a81826e6c340668 else 0) else (if j = 711 then 0x80001871d36b66d5e6798fe1547a8863a74 else 0)))) else (if j < 769 then (if j < 764 then (if j < 763 then (if j = 712 then 0x800016a58d89e8d6b26483e2a4ba8865271 else 0) else (if j = 763 then 0x80001a5e7337a5758a5c9aa074927e62667 else 0)) else (if j < 765 then (if j = 764 then 0x80001c7ada0364c4f270a75fc4826c5e66b else 0) else (if j = 765 then 0x80055cbae10065a51a4ea25fc51e5d64652 else 0))) else (if j < 772 then (if j < 771 then (if j = 769 then 0x80001a3627486435668b9ba0a46a7660279 else 0) else (if j = 771 then 0x80001735f970e6c6666f8b62549e7f63274 else 0)) else (if j < 775 then (if j = 772 then 0x8000193e6b3f64f61e7096a124ae7960670 else 0) else (if j = 775 then 0x8000191e39546625567495a134568063e72 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 506 oHint uHint (506+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 506 oHint uHint (506+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 506 oHint uHint (506+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 506 oHint uHint (506+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 506 oHint uHint (506+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 506 oHint uHint (506+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 506 oHint uHint (506+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 506 oHint uHint (506+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 506 oHint uHint (506+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 506 oHint uHint (506+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 506 oHint uHint (506+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 506 oHint uHint (506+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 506 oHint uHint (506+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 506 oHint uHint (506+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 506 oHint uHint (506+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 506 oHint uHint (506+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 506 oHint uHint (506+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 506 oHint uHint (506+k)) 272 5 := by
  decide +kernel


theorem checked : Rows 506 507 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272)))))

end Row506

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
