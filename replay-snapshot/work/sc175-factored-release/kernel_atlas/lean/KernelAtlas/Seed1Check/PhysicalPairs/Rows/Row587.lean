import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row587

private def oHint (j : Nat) : Nat := (if j < 745 then (if j < 705 then (if j < 701 then (if j = 700 then 0x5ba17ffc136de334e6d2b114a82c058cfa5 else 0) else (if j = 701 then 0x62e09ffc0b7ce1b4faafab958828487d3ad else 0)) else (if j < 730 then (if j = 705 then 0x5ea01ffc3b68a14516d2b054f814367bbc0 else 0) else (if j < 731 then (if j = 730 then 0x609bcc0a8b1ae319219556a5899801efe1e else 0) else (if j = 731 then 0x631b3c2e401d226995bd5ae3d99c01ea63c else 0)))) else (if j < 749 then (if j < 746 then (if j = 745 then 0x605f5ffc7559a1c4f6d3ac96180c4f7d79f else 0) else (if j = 746 then 0x5c9e6ee50d4562150ec8a217587401a5b45 else 0)) else (if j < 751 then (if j = 749 then 0x605d3cf9c9376225a2988eda090801ca2af else 0) else (if j < 774 then (if j = 751 then 0x661df87ad8402296d62e741ec9982dffda9 else 0) else (if j = 774 then 0xa164d8de7b36209ac1ba4daaa687c2af401 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 641 then (if j < 625 then (if j < 622 then (if j = 620 then 0x8006862e5295119aedfd41e6a9cc3bffddf else 0) else (if j < 624 then (if j = 622 then 0x800a45f2188f958b71fb4865899857ffdc9 else 0) else (if j = 624 then 0x800ad60a2d8ed29baa034625d99450ffdd4 else 0))) else (if j < 627 then (if j = 625 then 0x800ba5b1ff8a163bbe1849a5396867ffdc4 else 0) else (if j < 629 then (if j = 627 then 0x800b662a1898922bedde46a549bc48ffdd9 else 0) else (if j = 629 then 0x800df5cdf79154bc25fb4a24d98062ffdc6 else 0)))) else (if j < 644 then (if j < 642 then (if j = 641 then 0x800ab84d518ad6a86ee0739a595809ffe2a else 0) else (if j < 643 then (if j = 642 then 0x800b68955b8d54e832e774d9e96804ffe2d else 0) else (if j = 643 then 0x800b6891518e15083ee7741a096410ffe22 else 0))) else (if j < 709 then (if j < 708 then (if j = 644 then 0x800be8d55d9152e7f2f475d9897809ffe26 else 0) else (if j = 708 then 0x8009f899679490e7ef0d7718897801fd642 else 0)) else (if j < 710 then (if j = 709 then 0x800c27c54c90d5181f1b7659695001f6a5d else 0) else (if j = 710 then 0x80080895479c0de72b748c54c8cc01ca722 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 587 oHint uHint (587+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 587 oHint uHint (587+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 587 oHint uHint (587+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 587 oHint uHint (587+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 587 oHint uHint (587+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 587 oHint uHint (587+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 587 oHint uHint (587+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 587 oHint uHint (587+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 587 oHint uHint (587+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 587 oHint uHint (587+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 587 oHint uHint (587+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 587 oHint uHint (587+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 587 oHint uHint (587+k)) 192 4 := by
  decide +kernel


theorem checked : Rows 587 588 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192))))

end Row587

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
