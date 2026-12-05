import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row546

private def oHint (j : Nat) : Nat := (if j < 569 then (if j < 566 then (if j < 564 then (if j = 562 then 0x4ea7a7ebff578ed5f23a2ee6a62e327673f else 0) else (if j < 565 then (if j = 564 then 0x4ae897e7ff454fc60e6d29e826162d73f4f else 0) else (if j = 565 then 0x4c689877ff4f0ee5a64b27e9160e2c79735 else 0))) else (if j < 567 then (if j = 566 then 0x4668084fff440c95e694236ab5e2367533e else 0) else (if j < 568 then (if j = 567 then 0x4f271893ff5f0c45aa2a2de7264e417771e else 0) else (if j = 568 then 0x4a2808ebff534bc57a57266aa5f23179b23 else 0)))) else (if j < 572 then (if j < 570 then (if j = 569 then 0x4c67086fff564b55ea572ba8b60a3677f2a else 0) else (if j < 571 then (if j = 570 then 0x4d6927cfff4a90f5f6512ce8e5ce0b7a751 else 0) else (if j = 571 then 0x4be7f84fff534d45d65229ea05be1d7c734 else 0))) else (if j < 573 then (if j = 572 then 0x4da79797ff540e86325331a7b5d21977b4d else 0) else (if j < 574 then (if j = 573 then 0x5067e84bff5e4ef5921c2fa805fe1f7cf2a else 0) else (if j = 574 then 0x4c28082fff568ea596452c6876062676f3e else 0)))))

private def uHint (j : Nat) : Nat := (if j < 722 then (if j < 632 then (if j < 580 then (if j < 577 then (if j = 576 then 0x803ff3e6bd811dbc794eafa39595a0572a8 else 0) else (if j < 579 then (if j = 577 then 0x803ff49a9872980c8dd4aa254615b14fa8e else 0) else (if j = 579 then 0x803ff3c6a976587d65acb5a1e5b1c45368d else 0))) else (if j < 581 then (if j = 580 then 0x803ff47a8d6a524d9223b0a36635d54ba75 else 0) else (if j < 631 then (if j = 581 then 0x803ff48a9f8853ae4950ac62f5a9be536aa else 0) else (if j = 631 then 0x803ff9588479b63891bb78b94848ab92985 else 0)))) else (if j < 658 then (if j < 646 then (if j = 632 then 0x803ff678aa9aab683e897f7a181cc082593 else 0) else (if j < 647 then (if j = 646 then 0x803ff436518fdb1c7994a766b5a5af5428f else 0) else (if j = 647 then 0x803ff326ab7f980ded92aa6585c5a2526a2 else 0))) else (if j < 711 then (if j = 658 then 0x803ff2a22d88d63f59cbac6275bdd7476c3 else 0) else (if j < 720 then (if j = 711 then 0x80001c692b8ce6157dccc391893a3b585ee else 0) else (if j = 720 then 0x800016a91186e5997a74599a88f61f99232 else 0))))) else (if j < 733 then (if j < 729 then (if j < 726 then (if j = 722 then 0x80001831755a26493e6857da091e3e96623 else 0) else (if j < 727 then (if j = 726 then 0x800014713491e60a6a6e5919a8ea199d63a else 0) else (if j = 727 then 0x8000187db84868f91a375a19493e4f94a14 else 0))) else (if j < 730 then (if j = 729 then 0x80001641786ea55a1e645819690e329b22a else 0) else (if j < 731 then (if j = 730 then 0x80001bc61910ac27c2095d19596e5f8ea02 else 0) else (if j = 731 then 0x8003ab8e15006b48ca295fd8a94e5a8fe09 else 0)))) else (if j < 763 then (if j < 734 then (if j = 733 then 0x80001741c05665f9825b599979224096221 else 0) else (if j < 738 then (if j = 734 then 0x8000157dba70a639e6495c5959123397e24 else 0) else (if j = 738 then 0x800014b9cd6e252aa2565b18a9062e9ba2c else 0))) else (if j < 764 then (if j = 763 then 0x80001df14774e71519b6ca10494636551f7 else 0) else (if j < 769 then (if j = 764 then 0x80001fe5425726b479e2d0cf393e2a52605 else 0) else (if j = 769 then 0x80001dfd2f78647511eac9d0a92e2f565fa else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 546 oHint uHint (546+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 546 oHint uHint (546+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 546 oHint uHint (546+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 546 oHint uHint (546+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 546 oHint uHint (546+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 546 oHint uHint (546+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 546 oHint uHint (546+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 546 oHint uHint (546+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 546 oHint uHint (546+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 546 oHint uHint (546+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 546 oHint uHint (546+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 546 oHint uHint (546+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 546 oHint uHint (546+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 546 oHint uHint (546+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 546 oHint uHint (546+k)) 224 13 := by
  decide +kernel


theorem checked : Rows 546 547 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224))))

end Row546

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
