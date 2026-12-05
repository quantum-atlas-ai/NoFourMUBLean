import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row557

private def oHint (j : Nat) : Nat := (if j < 603 then (if j < 601 then (if j < 600 then (if j = 599 then 0x40d3402dd6ac7ae5424987aaea4dcc006d4 else 0) else (if j = 600 then 0x4ad4600603ac76b5b6508aaa5a19c411aa0 else 0)) else (if j < 602 then (if j = 601 then 0x45d0613594b13b04e24b7d697a9e0a006c1 else 0) else (if j = 602 then 0x4a4f5049cfb93bc49a3284a5db3606006bd else 0))) else (if j < 605 then (if j < 604 then (if j = 603 then 0x51cde0e580bd7bf5062c76a59b7a4a006a3 else 0) else (if j = 604 then 0x498e127170b17c93b25278669b6e0d006cf else 0)) else (if j < 606 then (if j = 605 then 0x4c8e00b997bc3b64724f7ca80b1a27006a1 else 0) else (if j < 607 then (if j = 606 then 0x4ace612d79b73c344a5f79a95b4607006ad else 0) else (if j = 607 then 0x578a52f14dbc7cb3c2256b627c427d0069f else 0)))))

private def uHint (j : Nat) : Nat := (if j < 763 then (if j < 671 then (if j < 645 then (if j = 639 then 0x803a96252b66d8f873ff7b90a559e57f7cc else 0) else (if j < 658 then (if j = 645 then 0x803936ed416d1517efff7a113579ee7e7be else 0) else (if j = 658 then 0x80001679a8a0c89d42589c5a69a13b60ec4 else 0))) else (if j < 711 then (if j = 671 then 0x803ff382786ef4f83190d5a24714788b21f else 0) else (if j < 712 then (if j = 711 then 0x80001aa16f9028769d7254b197d2128397f else 0) else (if j = 712 then 0x8000190166a129175567543037c21b8598b else 0)))) else (if j < 768 then (if j < 764 then (if j = 763 then 0x80001b9dba74e9c681484ef2a7ca1385d7d else 0) else (if j < 765 then (if j = 764 then 0x80001dcdc84f2835c58d5532c801fb80582 else 0) else (if j = 765 then 0x80001d5611426b05fd5a4ff267ee0c84582 else 0))) else (if j < 769 then (if j = 768 then 0x8000197da99129576d3c4d7167aa1f89187 else 0) else (if j < 775 then (if j = 769 then 0x80001c697c76e56619ab5931d80dfe7e981 else 0) else (if j = 775 then 0x80001a79b588a896396a51f167e2198557b else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 557 oHint uHint (557+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 557 oHint uHint (557+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 557 oHint uHint (557+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 557 oHint uHint (557+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 557 oHint uHint (557+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 557 oHint uHint (557+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 557 oHint uHint (557+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 557 oHint uHint (557+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 557 oHint uHint (557+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 557 oHint uHint (557+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 557 oHint uHint (557+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 557 oHint uHint (557+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 557 oHint uHint (557+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 557 oHint uHint (557+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 557 oHint uHint (557+k)) 224 2 := by
  decide +kernel


theorem checked : Rows 557 558 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224))))

end Row557

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
