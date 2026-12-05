import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row498

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 657 then (if j < 630 then (if j < 531 then (if j < 519 then (if j = 510 then 0x80001861615eddaae27dada5944de16c649 else 0) else (if j = 519 then 0x803ff72a18aace5a81ef9950f70f6d639ce else 0)) else (if j < 544 then (if j = 531 then 0x800017e2c294d5cab8eb8ca4498936aad49 else 0) else (if j < 551 then (if j = 544 then 0x8000186e3095da0a5d288c6479453da6963 else 0) else (if j = 551 then 0x80001b0a6c8c0e19c9518626c93939a6d5a else 0)))) else (if j < 653 then (if j < 632 then (if j = 630 then 0x800016d66781d306a30e72ada855337a626 else 0) else (if j < 649 then (if j = 632 then 0x800013d27a9c070ac6ff722dc8690d82a2a else 0) else (if j = 649 then 0x8000174e118a464eddd291a298214ea4db0 else 0))) else (if j < 655 then (if j = 653 then 0x800017461693836ef1d18fe1a82164a8da0 else 0) else (if j < 656 then (if j = 655 then 0x8006d7161193401f65fb8ea207f9799f9b8 else 0) else (if j = 656 then 0x800646720c9bc01f7e008ca1f8098ca01aa else 0))))) else (if j < 731 then (if j < 722 then (if j < 710 then (if j = 657 then 0x800a9709f59bc01f79f38da137e5919cdc1 else 0) else (if j = 710 then 0x803ff27dd6a09cf5efc0cc172836469e092 else 0)) else (if j < 727 then (if j = 722 then 0x80001ac66a3924253e72b01dd432516c258 else 0) else (if j < 730 then (if j = 727 then 0x80001af2902fe5f53e4aaf5d843e5d6da4b else 0) else (if j = 730 then 0x80023d46f80067d44e2abadd14065a6be3e else 0)))) else (if j < 741 then (if j < 733 then (if j = 731 then 0x80057cbed5006605b233b21d44ce4c6d634 else 0) else (if j < 736 then (if j = 733 then 0x80001a6698352385766ab15e244e476c651 else 0) else (if j = 736 then 0x80001c8ae80ba5d4aa44bc9d84124c6b23e else 0))) else (if j < 742 then (if j = 741 then 0x80359e3d8b7899242668ffda8611bd75942 else 0) else (if j < 743 then (if j = 742 then 0x8035de4161675924bab2ffdb6621ae7613c else 0) else (if j = 743 then 0x80364e219b7fd814ae32ffdb05f5c272549 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 498 oHint uHint (498+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 498 oHint uHint (498+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 498 oHint uHint (498+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 498 oHint uHint (498+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 498 oHint uHint (498+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 498 oHint uHint (498+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 498 oHint uHint (498+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 498 oHint uHint (498+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 498 oHint uHint (498+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 498 oHint uHint (498+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 498 oHint uHint (498+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 498 oHint uHint (498+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 498 oHint uHint (498+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 498 oHint uHint (498+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 498 oHint uHint (498+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 498 oHint uHint (498+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 498 oHint uHint (498+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 498 oHint uHint (498+k)) 272 13 := by
  decide +kernel


theorem checked : Rows 498 499 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272)))))

end Row498

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
