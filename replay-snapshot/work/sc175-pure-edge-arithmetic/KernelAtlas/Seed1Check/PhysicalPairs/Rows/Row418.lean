import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row418

private def oHint (j : Nat) : Nat := (if j < 451 then (if j < 449 then (if j < 442 then (if j = 441 then 0xc3a6aadd5e7c980ffc7cb8d5b798dae0582 else 0) else (if j = 442 then 0xc627ab555f779a0ffc51b714578cefe1d83 else 0)) else (if j < 450 then (if j = 449 then 0xc2ea3afd407419affc9acd15671903c6d8d else 0) else (if j = 450 then 0xc3a78af15f7a575ffc8abe53f7b4f6d8183 else 0))) else (if j < 453 then (if j < 452 then (if j = 451 then 0xc76a6b6d39721aaffc7cc615c710e8db96d else 0) else (if j = 452 then 0xc3a82ac1507a56effcabc715776ce0d158d else 0)) else (if j < 454 then (if j = 453 then 0xc269fab94674d86ffcb6c595e76ce0cf593 else 0) else (if j < 455 then (if j = 454 then 0xc2e90af5587717affc98c31327b50bce58e else 0) else (if j = 455 then 0xc6abdb95366e998ffc97cdd4571110d5156 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 571 then (if j < 566 then (if j < 563 then (if j = 440 then 0x803903ad6dbd124aa2ea56a6061341dfc01 else 0) else (if j < 565 then (if j = 563 then 0x8000180a09971b8a454b6627085512f1913 else 0) else (if j = 565 then 0x8000181233979b8a312167a70878f5efd27 else 0))) else (if j < 568 then (if j < 567 then (if j = 566 then 0x800017324e9a9a5a992c6727b860fef1516 else 0) else (if j = 567 then 0x800018a268951599fd3e666758b4ece853d else 0)) else (if j < 569 then (if j = 568 then 0x8000177a6fa0590a690266e7b8acddf0d26 else 0) else (if j = 569 then 0x800017d2529c970a414264e7a8a0f8eed1f else 0)))) else (if j < 688 then (if j < 615 then (if j < 573 then (if j = 571 then 0x8000175e2fa51aba1d2e642798a4f6f2518 else 0) else (if j = 573 then 0x80001806399e99f9994064a748bcf0eb135 else 0)) else (if j < 635 then (if j = 615 then 0x8000191e8867aa23e9f8756a254d748c29e else 0) else (if j = 635 then 0x800014b3a943268622258862761dca696cb else 0))) else (if j < 696 then (if j < 690 then (if j = 688 then 0x800015cf8b4e65e605e38a622601c46a2cf else 0) else (if j = 690 then 0x800013d72f786316d20f8421b6b1b9696cf else 0)) else (if j < 762 then (if j = 696 then 0x80001417436e64d64a1a8660f675c169ad8 else 0) else (if j = 762 then 0x8000160d787d2327baed50d879b4b2987be else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 418 oHint uHint (418+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 418 oHint uHint (418+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 418 oHint uHint (418+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 418 oHint uHint (418+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 418 oHint uHint (418+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 418 oHint uHint (418+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 418 oHint uHint (418+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 418 oHint uHint (418+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 418 oHint uHint (418+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 418 oHint uHint (418+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 418 oHint uHint (418+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 418 oHint uHint (418+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 418 oHint uHint (418+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 418 oHint uHint (418+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 418 oHint uHint (418+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 418 oHint uHint (418+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 418 oHint uHint (418+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 418 oHint uHint (418+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 418 oHint uHint (418+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 418 oHint uHint (418+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 418 oHint uHint (418+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 418 oHint uHint (418+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 418 oHint uHint (418+k)) 352 13 := by
  decide +kernel


theorem checked : Rows 418 419 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352)))))

end Row418

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
