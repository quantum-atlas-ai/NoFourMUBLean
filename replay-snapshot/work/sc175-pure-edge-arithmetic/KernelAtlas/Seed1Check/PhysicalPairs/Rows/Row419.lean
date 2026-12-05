import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row419

private def oHint (j : Nat) : Nat := (if j < 452 then (if j < 442 then (if j = 441 then 0xc7e7fb5d747357bffc6eba54675920eed1e else 0) else (if j < 450 then (if j = 442 then 0xcbea0c09816cd84ffc48bcd2e70549f2108 else 0) else (if j = 450 then 0xc8294b857b6f56affc7ec292a7513ee4d23 else 0))) else (if j < 453 then (if j = 452 then 0xc7a98b3d6870974ffc94ca14771d1adc93d else 0) else (if j < 454 then (if j = 453 then 0xc72beb456169d8cffc9cca94f6f91cdb93c else 0) else (if j = 454 then 0xc86b6b9d7b6a96effc88cb11b72953d9931 else 0))))

private def uHint (j : Nat) : Nat := (if j < 569 then (if j = 440 then 0x803a73c184c00fca7ef26124067365ce001 else 0) else (if j < 697 then (if j = 569 then 0x800018024b9dd70a3d3968e3695138e88fe else 0) else (if j = 697 then 0x80001632f95ba2469e388b9b4791a34877c else 0)))

private theorem pass000 :
    segment (fun k => checkPair 419 oHint uHint (419+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 419 oHint uHint (419+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 419 oHint uHint (419+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 419 oHint uHint (419+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 419 oHint uHint (419+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 419 oHint uHint (419+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 419 oHint uHint (419+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 419 oHint uHint (419+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 419 oHint uHint (419+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 419 oHint uHint (419+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 419 oHint uHint (419+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 419 oHint uHint (419+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 419 oHint uHint (419+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 419 oHint uHint (419+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 419 oHint uHint (419+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 419 oHint uHint (419+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 419 oHint uHint (419+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 419 oHint uHint (419+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 419 oHint uHint (419+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 419 oHint uHint (419+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 419 oHint uHint (419+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 419 oHint uHint (419+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 419 oHint uHint (419+k)) 352 12 := by
  decide +kernel


theorem checked : Rows 419 420 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352)))))

end Row419

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
