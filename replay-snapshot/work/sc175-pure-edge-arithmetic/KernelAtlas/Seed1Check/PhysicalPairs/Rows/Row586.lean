import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row586

private def oHint (j : Nat) : Nat := (if j < 748 then (if j < 747 then (if j = 706 then 0x621edffc8e5ce184c2baa4d8c820a1902f2 else 0) else (if j = 747 then 0x5f1dcffcf73c613532bba1194848829d2d9 else 0)) else (if j < 749 then (if j = 748 then 0x519d6ffda81363f45abaa259e87024c9e68 else 0) else (if j < 750 then (if j = 749 then 0x501ca9f71f13e206466a89ddd8e811ffda9 else 0) else (if j = 750 then 0x5a1d5547ca3f5f87a20d7be1090c76ffd44 else 0))))

private def uHint (j : Nat) : Nat := (if j < 642 then (if j < 627 then (if j < 624 then (if j = 620 then 0x800015e66292900b460c4e66a8e88fd5e3c else 0) else (if j < 625 then (if j = 624 then 0x8000154a428d4e0d0e134826e8d84bebe41 else 0) else (if j = 625 then 0x800014b60687d27d4a314ae628ac4ff0637 else 0))) else (if j < 629 then (if j = 627 then 0x8000156e229b4d4d79df46e6791c3eefe3a else 0) else (if j < 633 then (if j = 629 then 0x80002481f7934e9e9608446688ec14ffe39 else 0) else (if j = 633 then 0x8000113bc86e9cca25d04fa908eea1aa0b0 else 0)))) else (if j < 690 then (if j < 643 then (if j = 642 then 0x800019012890916853247e1968ec7bfe1c2 else 0) else (if j < 644 then (if j = 643 then 0x800018fd139350f86b307ed908e87cfc5ca else 0) else (if j = 644 then 0x800019691a994d27ff4e8217d91064fe9d7 else 0))) else (if j < 708 then (if j < 691 then (if j = 690 then 0x8000111779909bea5da44e685912a1a94bb else 0) else (if j = 691 then 0x800010fbff679b1a21e24ea8791292ad8b4 else 0)) else (if j < 709 then (if j = 708 then 0x80001901399b4c17ff528297590879f41f4 else 0) else (if j = 709 then 0x800017d5089691283f7d7dd8c8dc5cfddf1 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 586 oHint uHint (586+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 586 oHint uHint (586+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 586 oHint uHint (586+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 586 oHint uHint (586+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 586 oHint uHint (586+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 586 oHint uHint (586+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 586 oHint uHint (586+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 586 oHint uHint (586+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 586 oHint uHint (586+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 586 oHint uHint (586+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 586 oHint uHint (586+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 586 oHint uHint (586+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 586 oHint uHint (586+k)) 192 5 := by
  decide +kernel


theorem checked : Rows 586 587 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192))))

end Row586

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
