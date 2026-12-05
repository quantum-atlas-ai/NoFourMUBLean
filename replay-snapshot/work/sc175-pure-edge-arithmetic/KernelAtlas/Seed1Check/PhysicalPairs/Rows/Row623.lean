import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row623

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 662 then (if j < 641 then (if j < 638 then (if j < 636 then (if j = 634 then 0x803ffbe9e1526914ae28571c7b4e5a9295e else 0) else (if j < 637 then (if j = 636 then 0x800015b56c942a08222d5058c9222e84aad else 0) else (if j = 637 then 0x8000163942a1a548ba2a4dd7d9423f8829c else 0))) else (if j < 639 then (if j = 638 then 0x8000165daa8869c891dd561a08f23081a97 else 0) else (if j < 640 then (if j = 639 then 0x800015697a866d28be0e5019692628846ac else 0) else (if j = 640 then 0x8000167d5595a479ba034ed8392a448968d else 0)))) else (if j < 644 then (if j < 642 then (if j = 641 then 0x800014f1069e28c94a6647970976378caad else 0) else (if j < 643 then (if j = 642 then 0x800015ed269ae598a6724c17a9263a8aaaa else 0) else (if j = 643 then 0x800015bcdba96319967d45d6397a488fea0 else 0))) else (if j < 660 then (if j < 659 then (if j = 644 then 0x8000168503a6a018ea8a4ad6f92e498d69b else 0) else (if j = 659 then 0x80001875d98419880a606d63b7f5db8362b else 0)) else (if j < 661 then (if j = 660 then 0x8000187e117a9ef75e2271a3d821e683202 else 0) else (if j = 661 then 0x80001819e2881e86c6606ee2a835fc84600 else 0))))) else (if j < 669 then (if j < 665 then (if j < 663 then (if j = 662 then 0x80001969cb909767664a716397f5ee7b228 else 0) else (if j < 664 then (if j = 663 then 0x8000184dda89d4d7ceac6ae3a79de283e43 else 0) else (if j = 664 then 0x80001925e4865b972a3672a38811ec7f60f else 0))) else (if j < 667 then (if j < 666 then (if j = 665 then 0x8000197dfe965bf6cdd87523d875fe755fc else 0) else (if j = 666 then 0x800018f2128f5587524a7164b7d9ed7a621 else 0)) else (if j < 668 then (if j = 667 then 0x8000194a2a8bdc3669f776a4584df37a5ef else 0) else (if j = 668 then 0x8000183a228d5e06ea0271a3e87df27ddf2 else 0)))) else (if j < 685 then (if j < 677 then (if j = 669 then 0x8000182de6961a263e876da2b8120b8060d else 0) else (if j < 683 then (if j = 677 then 0x803866edb17918162fa35ba20521e0553ff else 0) else (if j = 683 then 0x80389695848c96f62faa5be21501f650bff else 0))) else (if j < 708 then (if j < 707 then (if j = 685 then 0x803897891b8a195687a65c232529e54d7ff else 0) else (if j = 707 then 0x800014f952a1a7d826644e57495e2f88aac else 0)) else (if j < 709 then (if j = 708 then 0x800015bd08b05dc95e9a4995898e4192292 else 0) else (if j = 709 then 0x80001444efaae57906be4695999637912af else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 623 oHint uHint (623+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 623 oHint uHint (623+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 623 oHint uHint (623+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 623 oHint uHint (623+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 623 oHint uHint (623+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 623 oHint uHint (623+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 623 oHint uHint (623+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 623 oHint uHint (623+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 623 oHint uHint (623+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 623 oHint uHint (623+k)) 144 16 := by
  decide +kernel


theorem checked : Rows 623 624 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144))))

end Row623

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
