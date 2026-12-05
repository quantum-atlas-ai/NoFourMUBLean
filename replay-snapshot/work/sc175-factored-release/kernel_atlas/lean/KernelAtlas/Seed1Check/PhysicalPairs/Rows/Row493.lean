import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row493

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 631 then (if j < 568 then (if j < 563 then (if j < 544 then (if j < 531 then (if j = 519 then 0x803ff74e07a850aab5cd955a669b0d5a1ea else 0) else (if j = 531 then 0x80001832ce94550ac8d584abb9a0e6a4556 else 0)) else (if j < 551 then (if j = 544 then 0x800018ba3d94196a7512856a6954fda216e else 0) else (if j < 562 then (if j = 551 then 0x80001b667d8a8d29c5407e2df91cf3a016c else 0) else (if j = 562 then 0x80001925aa5e21c93e2a8799f6760697641 else 0)))) else (if j < 565 then (if j < 564 then (if j = 563 then 0x8000183d696764e9d22a845ae681f799a3e else 0) else (if j = 564 then 0x80001835bc54e529ee188459d65e1e98a37 else 0)) else (if j < 566 then (if j = 565 then 0x80001839d965256999cb859ae5e62b98e30 else 0) else (if j < 567 then (if j = 566 then 0x8000173de960652a5dde819ab60a259c631 else 0) else (if j = 567 then 0x800019160e625ff95dcf88da25ea2699a34 else 0))))) else (if j < 573 then (if j < 570 then (if j < 569 then (if j = 568 then 0x800017ca27696449b192849b158e409aa2c else 0) else (if j = 569 then 0x80001855d467e199b1f4851ac6260e9b23b else 0)) else (if j < 571 then (if j = 570 then 0x80001811856ce6e8fe17835b465e1194a40 else 0) else (if j < 572 then (if j = 571 then 0x800017d9a575652959e9839bc61a0d98a3c else 0) else (if j = 572 then 0x8000188d756a23191a4b841aa6b5ef9624e else 0)))) else (if j < 581 then (if j < 574 then (if j = 573 then 0x800018b5bf72e3f8a9e2871b66021695e3d else 0) else (if j = 574 then 0x80001866016463790ddb84da16123895a38 else 0)) else (if j < 583 then (if j = 581 then 0x800017fe21868cbd619e8826d89111a1dbd else 0) else (if j < 630 then (if j = 583 then 0x8000178e338c462e4dbd866738891aa3db0 else 0) else (if j = 630 then 0x800016b67982517693216ef18848f377e43 else 0)))))) else (if j < 669 then (if j < 653 then (if j < 648 then (if j < 632 then (if j = 631 then 0x80001872755fd6f86e7275f1580cfe76e33 else 0) else (if j = 632 then 0x8000138a8d9d851b070a6d71b854cc80e49 else 0)) else (if j < 649 then (if j = 648 then 0x8000170228848bfe09bf88a6f8591ba31b9 else 0) else (if j < 650 then (if j = 649 then 0x8000172e1f8a84af85ba89a7d85100a45c0 else 0) else (if j = 650 then 0x8000176dfa8d0d2ddda6892628611aa49bd else 0)))) else (if j < 655 then (if j < 654 then (if j = 653 then 0x800017222594428f6db487a6d8511ba81ad else 0) else (if j = 654 then 0x8000170a0c96c5fe9dca856768911da29b1 else 0)) else (if j < 656 then (if j = 655 then 0x8007c6fa1d93401fa9e486e66821419ddc7 else 0) else (if j < 657 then (if j = 656 then 0x800706561a9b801fc9e784e66831529e5b8 else 0) else (if j = 657 then 0x800b16f2019c001fbdda86a5280d5d9b5cd else 0))))) else (if j < 733 then (if j < 722 then (if j < 710 then (if j = 669 then 0x8036c67195eb5574ea8f5fe27ffd3a67185 else 0) else (if j = 710 then 0x803ff26dc2a25ae647ddc99ac88a069e08e else 0)) else (if j < 730 then (if j = 722 then 0x80001a7a6a3fe3254676a9e19452216ba5e else 0) else (if j < 731 then (if j = 730 then 0x80001d47050067142633b820b3f62a6ae47 else 0) else (if j = 731 then 0x8003ecb6e0006555a239af2084d2216c63b else 0)))) else (if j < 741 then (if j < 736 then (if j = 733 then 0x80001a1a9c3aa2957e6eab21d46e176ba58 else 0) else (if j = 736 then 0x80001c32eb1264b4c248b6215442176ae44 else 0)) else (if j < 742 then (if j = 741 then 0x8036ae8d807519444e61ffdf96256871153 else 0) else (if j < 743 then (if j = 742 then 0x80370e8d55629954eaadffe0863d567194d else 0) else (if j = 743 then 0x80376e71927cd824d627ffe016056e6d95b else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 493 oHint uHint (493+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 493 oHint uHint (493+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 493 oHint uHint (493+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 493 oHint uHint (493+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 493 oHint uHint (493+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 493 oHint uHint (493+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 493 oHint uHint (493+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 493 oHint uHint (493+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 493 oHint uHint (493+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 493 oHint uHint (493+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 493 oHint uHint (493+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 493 oHint uHint (493+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 493 oHint uHint (493+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 493 oHint uHint (493+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 493 oHint uHint (493+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 493 oHint uHint (493+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 493 oHint uHint (493+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 493 oHint uHint (493+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 493 oHint uHint (493+k)) 288 2 := by
  decide +kernel


theorem checked : Rows 493 494 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288)))))

end Row493

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
