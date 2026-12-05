import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row604

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 711 then (if j < 613 then (if j < 610 then (if j < 609 then (if j = 608 then 0x803ff60cbe8a3c07e9e1776deab49a9e580 else 0) else (if j = 609 then 0x803ff78442803e6945aa702eeaa099a397d else 0)) else (if j < 611 then (if j = 610 then 0x803ff5b914a2b5b701d9762d0afcafa1562 else 0) else (if j < 612 then (if j = 611 then 0x803ff698d08db7c871be71edbae4a6a2d70 else 0) else (if j = 612 then 0x803ff624e890f55829ed786e8a8cab9a17f else 0)))) else (if j < 616 then (if j < 614 then (if j = 613 then 0x803ff63944b0efe6a5c27bad4aa0be9dd63 else 0) else (if j < 615 then (if j = 614 then 0x803ff7552ba9eed7818b75ecfab8bea3162 else 0) else (if j = 615 then 0x803ff77130acb436756278ebbae8a8a7d62 else 0))) else (if j < 617 then (if j = 616 then 0x803ff7a8d0903b67a16a7c2d3a7491a1d88 else 0) else (if j < 658 then (if j = 617 then 0x803ff7188490be37c1a6636f1ae8b8aad5f else 0) else (if j = 658 then 0x800016add195118b6e3a7e23094d619a9c3 else 0))))) else (if j < 770 then (if j < 756 then (if j < 712 then (if j = 711 then 0x8000148d1ba2a6997272815868c97495e82 else 0) else (if j = 712 then 0x80001238d7c868b9fa6f8019d8d1529be80 else 0)) else (if j < 768 then (if j = 756 then 0x800017d98196a7a781d7d38c4856094ea8f else 0) else (if j < 769 then (if j = 768 then 0x8000143d9991e559e645831808c97397279 else 0) else (if j = 769 then 0x80001689558024392e7b8256d8c98c91a89 else 0)))) else (if j < 773 then (if j < 771 then (if j = 770 then 0x800014954d9d2379d66e8197d8c96d97a87 else 0) else (if j < 772 then (if j = 771 then 0x800012916ba7267a0a6d831838c5609828a else 0) else (if j = 772 then 0x80001531f5642589da658615a8bd869368e else 0))) else (if j < 774 then (if j = 773 then 0x800013e1cb8b22fa525383d728c16d98684 else 0) else (if j < 775 then (if j = 774 then 0x800011fd8eac251a96507e1928c95b9da7d else 0) else (if j = 775 then 0x800014eda387a609265b8497b8d17c92282 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 604 oHint uHint (604+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 604 oHint uHint (604+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 604 oHint uHint (604+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 604 oHint uHint (604+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 604 oHint uHint (604+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 604 oHint uHint (604+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 604 oHint uHint (604+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 604 oHint uHint (604+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 604 oHint uHint (604+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 604 oHint uHint (604+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 604 oHint uHint (604+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 604 oHint uHint (604+k)) 176 3 := by
  decide +kernel


theorem checked : Rows 604 605 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176))))

end Row604

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
