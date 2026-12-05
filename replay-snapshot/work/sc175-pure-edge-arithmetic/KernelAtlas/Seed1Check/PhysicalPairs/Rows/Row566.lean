import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row566

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 721 then (if j < 684 then (if j < 678 then (if j < 658 then (if j = 576 then 0x803ffab1ba7bd6660ebc51a5f55a35de15a else 0) else (if j = 658 then 0x803ff8692d73d7ea26db69e4857e3ec9150 else 0)) else (if j < 680 then (if j = 678 then 0x800018ef9b30aa76d11649b4b7962389162 else 0) else (if j = 680 then 0x800017a34a4b2627656d4af317c2228ad67 else 0))) else (if j < 714 then (if j < 713 then (if j = 684 then 0x80001a22cd3f6a27015547f167ba378d170 else 0) else (if j = 713 then 0x800018dab568283661644671b7ee368b96c else 0)) else (if j < 716 then (if j = 714 then 0x80001ce6273f6d26315347b027d63d8c17b else 0) else (if j < 720 then (if j = 716 then 0x8000173ea27565c7f566472f87ca3b8fd7f else 0) else (if j = 720 then 0x80001a795a932856859449edd77e5191187 else 0))))) else (if j < 730 then (if j < 725 then (if j < 723 then (if j = 721 then 0x80001c4157836ad5c96f45ef876e4f9217c else 0) else (if j = 723 then 0x800018ddcd8b28773d83466c4816578e18c else 0)) else (if j < 727 then (if j = 725 then 0x80001929919c6aa6dd50412df75e6a96583 else 0) else (if j < 728 then (if j = 727 then 0x80001a419e86eaf6c956412e176a6995581 else 0) else (if j = 728 then 0x80001a3585906926b56c43ee2776559418b else 0)))) else (if j < 736 then (if j < 731 then (if j = 730 then 0x80001d11a569ac35496243ef57a25491978 else 0) else (if j = 731 then 0x80001b35d261ab671d6141ed478a6495188 else 0)) else (if j < 739 then (if j = 736 then 0x80001a01e27d2986a56a426d57a26194587 else 0) else (if j < 740 then (if j = 739 then 0x8000183dd895aae7d11e3a2d57527699d90 else 0) else (if j = 740 then 0x80001752258be9d809363bebe77a7d99993 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 566 oHint uHint (566+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 566 oHint uHint (566+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 566 oHint uHint (566+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 566 oHint uHint (566+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 566 oHint uHint (566+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 566 oHint uHint (566+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 566 oHint uHint (566+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 566 oHint uHint (566+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 566 oHint uHint (566+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 566 oHint uHint (566+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 566 oHint uHint (566+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 566 oHint uHint (566+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 566 oHint uHint (566+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 566 oHint uHint (566+k)) 208 9 := by
  decide +kernel


theorem checked : Rows 566 567 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment pass112 (append_segment pass128 pass144)) (append_segment (append_segment pass160 pass176) (append_segment pass192 pass208))))

end Row566

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
