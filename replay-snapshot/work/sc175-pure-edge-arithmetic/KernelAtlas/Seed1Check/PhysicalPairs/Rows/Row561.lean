import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row561

private def oHint (j : Nat) : Nat := (if j < 603 then (if j < 601 then (if j < 600 then (if j = 599 then 0x3c15a005eca93a250a638ce9fa35a10b6d3 else 0) else (if j = 600 then 0x4796600614a9f5e582618ee91a09a51ca9a else 0)) else (if j < 602 then (if j = 601 then 0x3a116065a3b27cf43a7083e95acdd7006d2 else 0) else (if j = 602 then 0x44512005e7b7bbc43a4789647b4dda09ec0 else 0))) else (if j < 605 then (if j < 604 then (if j = 603 then 0x474e10158ec0fe445e457c645bde21006b1 else 0) else (if j = 604 then 0x3ccf11d57ab2be22de807fa67b95d1006e6 else 0)) else (if j < 606 then (if j = 605 then 0x430e4005a8bffd73c26282264b8604022a8 else 0) else (if j < 607 then (if j = 606 then 0x3e4f206d7fb9fe23828b81691b75d3006bb else 0) else (if j = 607 then 0x4c8a526159bf7ee2de4370a15cae4e006b1 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 763 then (if j < 710 then (if j < 671 then (if j = 658 then 0x800016e19ba088ed0e559d97f9e5336b2b4 else 0) else (if j = 671 then 0x803ff37a6a6df3a871aad6ddc770a18e615 else 0)) else (if j < 711 then (if j = 710 then 0x80365599927797f68fff7f10e5e2057ef7b else 0) else (if j < 712 then (if j = 711 then 0x80001a456f92a916a5745e2ec77e2c8c160 else 0) else (if j = 712 then 0x800018b968a269d751675d2da76a338dd6c else 0)))) else (if j < 768 then (if j < 764 then (if j = 763 then 0x80001b25bb77ea16994d596f777a2d8e560 else 0) else (if j < 765 then (if j = 764 then 0x80001d49ca52e875e5915faf47b61689565 else 0) else (if j = 765 then 0x80001cce15456b2629605aaec7aa268cd66 else 0))) else (if j < 769 then (if j = 768 then 0x80001921ad9269d77540572e8756379116b else 0) else (if j < 775 then (if j = 769 then 0x80001c017c79e60625ad62aed7ba1787563 else 0) else (if j = 775 then 0x80001a11b58b2916496e5b6ea78e328d55e else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 561 oHint uHint (561+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 561 oHint uHint (561+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 561 oHint uHint (561+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 561 oHint uHint (561+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 561 oHint uHint (561+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 561 oHint uHint (561+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 561 oHint uHint (561+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 561 oHint uHint (561+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 561 oHint uHint (561+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 561 oHint uHint (561+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 561 oHint uHint (561+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 561 oHint uHint (561+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 561 oHint uHint (561+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 561 oHint uHint (561+k)) 208 14 := by
  decide +kernel


theorem checked : Rows 561 562 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment pass112 (append_segment pass128 pass144)) (append_segment (append_segment pass160 pass176) (append_segment pass192 pass208))))

end Row561

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
