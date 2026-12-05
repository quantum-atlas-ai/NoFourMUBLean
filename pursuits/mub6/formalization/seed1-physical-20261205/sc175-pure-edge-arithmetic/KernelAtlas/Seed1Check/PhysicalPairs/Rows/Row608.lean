import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row608

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 741 then (if j < 676 then (if j < 671 then (if j < 656 then (if j < 655 then (if j = 637 then 0x800018ee00a19c5685e16ba148de2c8cda8 else 0) else (if j = 655 then 0x8000156e5c8f835c2ac95b23789163b5a04 else 0)) else (if j < 670 then (if j = 656 then 0x8002b5364192801cdeeb5d6278696fb7205 else 0) else (if j = 670 then 0x800015d53da427b7a6594292aa264ea226d else 0))) else (if j < 674 then (if j < 672 then (if j = 671 then 0x8000149552932f982a3940531a4a39a267c else 0) else (if j = 672 then 0x803ffc29e5326a36d9f73d9dbbd249a3968 else 0)) else (if j < 675 then (if j = 674 then 0x803ffd55ea4e2874bddd3bddfb3a65a9161 else 0) else (if j = 675 then 0x803ffd918a49acc64d9939de6b6a3aad172 else 0)))) else (if j < 702 then (if j < 696 then (if j < 691 then (if j = 676 then 0x803ffc69bc4265c6d6173b5f8b5e4ba5168 else 0) else (if j = 691 then 0x80372566226c17a6e39e491ed5a1ce6dfff else 0)) else (if j < 699 then (if j = 696 then 0x8036d6a1a97bd8a68f9049605595c66abff else 0) else (if j = 699 then 0x8036f84d0f82d9b6ab8d48a195b5b7687ff else 0))) else (if j < 705 then (if j < 703 then (if j = 702 then 0x8036d8691f8cd7461f9947217595c7687ff else 0) else (if j = 703 then 0x8036a94c8b955836aba04622a5bdc5627ff else 0)) else (if j < 708 then (if j = 705 then 0x8036ea607e8e17d623ab452265b5ba67fff else 0) else (if j < 710 then (if j = 708 then 0x80001841e4a991275a8663a1681a2a915e5 else 0) else (if j = 710 then 0x8000179e0098586696926d21784a0794dc6 else 0)))))) else (if j < 752 then (if j < 746 then (if j < 743 then (if j < 742 then (if j = 741 then 0x80001a0102626708227b9395a412a1836a8 else 0) else (if j = 742 then 0x80001a4cca4826991ad29594a3b6b17fec3 else 0)) else (if j < 745 then (if j = 743 then 0x80001a711e63a5188e4194d5f42e92832a7 else 0) else (if j = 745 then 0x80362c20019158e597bd45a315c1c1663f1 else 0))) else (if j < 749 then (if j < 747 then (if j = 746 then 0x8032fd3401851b1567924ce31619cf68ba6 else 0) else (if j = 747 then 0x80346d88017d9b4563984aa2d5fdb96c7bf else 0)) else (if j < 750 then (if j = 749 then 0x80324fb8015f5db4e77e4e62e64dc96db86 else 0) else (if j < 751 then (if j = 750 then 0x802f1ffc8035e11583395562d6c9d071f37 else 0) else (if j = 751 then 0x80364ffcce1ae184b38347650639946afc7 else 0))))) else (if j < 757 then (if j < 755 then (if j < 754 then (if j = 752 then 0x800019652754e599a66991565422957febb else 0) else (if j = 754 then 0x800018898d5ca27a3a298c57f4b6747eeb6 else 0)) else (if j < 756 then (if j = 755 then 0x80001995374b615aba728f96d4367f7ded2 else 0) else (if j = 756 then 0x800018dd8146624a8e668dd6f492807bec7 else 0))) else (if j < 759 then (if j < 758 then (if j = 757 then 0x8000196d7a6721a92a298e17a4ba76812a8 else 0) else (if j = 758 then 0x80001a051d5ae2a8aaa190d5e44293812b8 else 0)) else (if j < 761 then (if j = 759 then 0x800019ad6e54216966679316e4ae727dab4 else 0) else (if j < 762 then (if j = 761 then 0x80001935a861a2ba05da8f5814d66d802a2 else 0) else (if j = 762 then 0x800018adb251df3b720c901934fa457aebf else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 608 oHint uHint (608+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 608 oHint uHint (608+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 608 oHint uHint (608+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 608 oHint uHint (608+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 608 oHint uHint (608+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 608 oHint uHint (608+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 608 oHint uHint (608+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 608 oHint uHint (608+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 608 oHint uHint (608+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 608 oHint uHint (608+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 608 oHint uHint (608+k)) 160 15 := by
  decide +kernel


theorem checked : Rows 608 609 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160))))

end Row608

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
