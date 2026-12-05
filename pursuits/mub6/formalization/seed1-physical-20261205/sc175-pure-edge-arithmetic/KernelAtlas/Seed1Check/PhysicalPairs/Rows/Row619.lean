import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row619

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 662 then (if j < 642 then (if j < 637 then (if j < 636 then (if j = 634 then 0x803ffb91cc4f29f4ba4b6260bc32387b137 else 0) else (if j = 636 then 0x800015e58590aa480a175b5c29020380292 else 0)) else (if j < 639 then (if j = 637 then 0x800016655d9de5a89a14595b892a1082e7e else 0) else (if j < 641 then (if j = 639 then 0x800015919083ad689dfc5a9c890a007fe93 else 0) else (if j = 641 then 0x80001521229a6939324c535ac9620a86a90 else 0)))) else (if j < 659 then (if j < 643 then (if j = 642 then 0x8000161d4296e5d88a5b57db49120d84e8a else 0) else (if j < 644 then (if j = 643 then 0x800015ecf9a523797a64525a396a1888e7f else 0) else (if j = 644 then 0x800016b920a22068ce73575ae9221986e78 else 0))) else (if j < 660 then (if j = 659 then 0x80001895ec821a28064474a5c849bc7ea09 else 0) else (if j < 661 then (if j = 660 then 0x8000189e27779fe74a0479e63885c47e1da else 0) else (if j = 661 then 0x80001839f8855f56ba4377250895dc7edd9 else 0))))) else (if j < 667 then (if j < 664 then (if j < 663 then (if j = 662 then 0x80001991de8f17c7622e7925c84dce76604 else 0) else (if j = 663 then 0x8000186dec885527ce95722597e5c57f623 else 0)) else (if j < 665 then (if j = 664 then 0x8000194dfa83dc471e1a7aa5d871cb7a5e8 else 0) else (if j < 666 then (if j = 665 then 0x800019a213951c96c1b97d2638dddb6fdd5 else 0) else (if j = 666 then 0x8000191a268d9607462e78e6c835cd75dfe else 0)))) else (if j < 707 then (if j < 668 then (if j = 667 then 0x8000196e4089dd0651da7da648b1d675dca else 0) else (if j < 669 then (if j = 668 then 0x8000185a388b5ee6d9e37865d8e1d7791cf else 0) else (if j = 669 then 0x8000184dfa945ab62e6d75a4f869ed7ade8 else 0))) else (if j < 708 then (if j = 707 then 0x800015316c9da8480e49599b093e0283290 else 0) else (if j < 709 then (if j = 708 then 0x800015f923abde393e815559797a158b273 else 0) else (if j = 709 then 0x8000147d0ba665d8f2a15299997e098a290 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 619 oHint uHint (619+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 619 oHint uHint (619+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 619 oHint uHint (619+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 619 oHint uHint (619+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 619 oHint uHint (619+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 619 oHint uHint (619+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 619 oHint uHint (619+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 619 oHint uHint (619+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 619 oHint uHint (619+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 619 oHint uHint (619+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 619 oHint uHint (619+k)) 160 4 := by
  decide +kernel


theorem checked : Rows 619 620 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160))))

end Row619

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
