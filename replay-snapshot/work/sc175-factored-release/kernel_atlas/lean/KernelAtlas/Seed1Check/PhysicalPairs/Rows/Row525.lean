import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row525

private def oHint (j : Nat) : Nat := (if j < 555 then (if j < 540 then (if j < 538 then (if j = 537 then 0xad17a962899e9952228600670a371e6b21e else 0) else (if j < 539 then (if j = 538 then 0xb0d818e2b0961af1e2960065e9e32a6a23d else 0) else (if j = 539 then 0xb219a962ad9b5a71c277006629e3116c649 else 0))) else (if j < 542 then (if j < 541 then (if j = 540 then 0xaf98d976a29e5ba15e770065aa231b6d632 else 0) else (if j = 541 then 0xb61998f2b49119923ea20065d9b31f6865b else 0)) else (if j < 554 then (if j = 542 then 0xb41a690ac2955cb156870064d9c3226c255 else 0) else (if j = 554 then 0xaed7d902809bdb821e910065ea533569a17 else 0)))) else (if j < 558 then (if j < 556 then (if j = 555 then 0xaf58995672a19cc1ba7800655a872c6ba15 else 0) else (if j < 557 then (if j = 556 then 0xb5da48aabe8c9bd202a70064f9b73367e56 else 0) else (if j = 557 then 0xb257c9068e979b91d6a30064da4b3768e2a else 0))) else (if j < 560 then (if j < 559 then (if j = 558 then 0xb359f93e939c1d91528100646a372c6be37 else 0) else (if j = 559 then 0xb7da38baa18f9ca1dab200640a033b6764c else 0)) else (if j < 561 then (if j = 560 then 0xb3d8f8b27997dda2169d00645a674a67220 else 0) else (if j = 561 then 0xb41969267a985a226e9d0065da2b2e67233 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 670 then (if j < 578 then (if j < 575 then (if j = 544 then 0x800015cdc168ac574e8f6e23165a4a66e92 else 0) else (if j = 575 then 0x8000176279961ee815675ab04980f0a8daa else 0)) else (if j < 629 then (if j = 578 then 0x800017ae6995993871a85ab019a0f9a859e else 0) else (if j < 658 then (if j = 629 then 0x8035f5b55777950ffe094027f685b4e3999 else 0) else (if j = 658 then 0x8000170dc6948fcb3e566927e9d932a35b4 else 0)))) else (if j < 741 then (if j < 671 then (if j = 670 then 0x803ff8cdec719375479216ea67b68c70abf else 0) else (if j = 671 then 0x803ff7d60f575dc6632b1eabe83a6c6d29a else 0)) else (if j < 742 then (if j = 741 then 0x80001908edaf6a94365b855859ca505a240 else 0) else (if j < 743 then (if j = 742 then 0x80001954d19f68c4ca9c8599097a5859644 else 0) else (if j = 743 then 0x8000198110abe9951dff8ad839b2415c238 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 525 oHint uHint (525+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 525 oHint uHint (525+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 525 oHint uHint (525+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 525 oHint uHint (525+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 525 oHint uHint (525+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 525 oHint uHint (525+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 525 oHint uHint (525+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 525 oHint uHint (525+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 525 oHint uHint (525+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 525 oHint uHint (525+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 525 oHint uHint (525+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 525 oHint uHint (525+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 525 oHint uHint (525+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 525 oHint uHint (525+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 525 oHint uHint (525+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 525 oHint uHint (525+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 525 oHint uHint (525+k)) 256 2 := by
  decide +kernel


theorem checked : Rows 525 526 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256)))))

end Row525

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
