import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row622

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 661 then (if j < 641 then (if j < 637 then (if j < 634 then (if j = 633 then 0x803ffb0dc0546af5da0f53daec323ea2924 else 0) else (if j < 636 then (if j = 634 then 0x803ffbb5e64e6aa46e365599ac4a659ed13 else 0) else (if j = 636 then 0x8000159961976908862e4995fa1e3299e57 else 0))) else (if j < 639 then (if j < 638 then (if j = 637 then 0x8000161936a52449162e4754fa3a459c649 else 0) else (if j = 638 then 0x80001651a68a28e905d3505769d63695a43 else 0)) else (if j < 640 then (if j = 639 then 0x800015517388ac792e074956aa1e2d99e56 else 0) else (if j = 640 then 0x800016654d98237a1e0349557a124d9ca3a else 0)))) else (if j < 644 then (if j < 642 then (if j = 641 then 0x800014c0f8a267c9a66e40940a7e3ca2a55 else 0) else (if j < 643 then (if j = 642 then 0x800015c9179ee458fe7c45d4ca263f9f255 else 0) else (if j = 643 then 0x80001590cdad2229e6883f934a7a4ea424c else 0))) else (if j < 659 then (if j < 645 then (if j = 644 then 0x80001664f4aa1ee93a9845142a224fa0a4a else 0) else (if j = 645 then 0x800016ad7e8f25c8b6194f1729c63496a4e else 0)) else (if j < 660 then (if j = 659 then 0x8000184ddc829c07d6536ce14925d891dcc else 0) else (if j = 660 then 0x8000185618786187161571618951e29219f else 0))))) else (if j < 668 then (if j < 664 then (if j < 662 then (if j = 661 then 0x800017f9e886a0e682536f205961fa929a0 else 0) else (if j < 663 then (if j = 662 then 0x80001955cc8fd9c7263a71e1191def891c7 else 0) else (if j = 663 then 0x80001829db8897279aa26b2128c9e2915e5 else 0))) else (if j < 666 then (if j < 665 then (if j = 664 then 0x8000190de9849e16e22872e1293deb8d9ac else 0) else (if j = 665 then 0x8000196203961e7681c475a18991ff8319b else 0)) else (if j < 667 then (if j = 666 then 0x800018d6178e57f70a3971a24901ee885c0 else 0) else (if j = 667 then 0x8000192e328aded60de677623955f686195 else 0)))) else (if j < 697 then (if j < 689 then (if j < 669 then (if j = 668 then 0x8000180e2a8c60a69df171e1d989f48999a else 0) else (if j = 669 then 0x8000180deb951c95f6796ea0692e0d8cdb0 else 0)) else (if j < 691 then (if j = 689 then 0x803ffc916d622ab50a054d1acc2a5d9e131 else 0) else (if j = 691 then 0x803ffbe9d05aa6f47e46545b7be263a090f else 0))) else (if j < 708 then (if j < 707 then (if j = 697 then 0x803ffd395f48a7a57660501d1c4a449a524 else 0) else (if j = 707 then 0x800014c545a5e6c87e6c47145a62339ea57 else 0)) else (if j < 709 then (if j = 708 then 0x80001588fcb39cc9aaa843d2ca764aa3a48 else 0) else (if j = 709 then 0x80001400deafa45956ce3f527aa63ba6e59 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 622 oHint uHint (622+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 622 oHint uHint (622+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 622 oHint uHint (622+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 622 oHint uHint (622+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 622 oHint uHint (622+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 622 oHint uHint (622+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 622 oHint uHint (622+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 622 oHint uHint (622+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 622 oHint uHint (622+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 622 oHint uHint (622+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 622 oHint uHint (622+k)) 160 1 := by
  decide +kernel


theorem checked : Rows 622 623 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160))))

end Row622

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
