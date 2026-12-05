import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row448

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 561 then (if j < 529 then (if j < 524 then (if j < 522 then (if j < 521 then (if j = 520 then 0x80001786fd8bd43b0cf2712aea6105a7161 else 0) else (if j = 521 then 0x8000179aae8f974ad90873a97a4906a9968 else 0)) else (if j < 523 then (if j = 522 then 0x800018ced48c144ab8dd71ab1a24fda796e else 0) else (if j = 523 then 0x80001846aa81d71a613972ea69e91da2d76 else 0))) else (if j < 526 then (if j < 525 then (if j = 524 then 0x8000181ab59396ba2d0472aa1a4907a4d72 else 0) else (if j = 525 then 0x800018fabc8891ca51396faad9fd19a556f else 0)) else (if j < 527 then (if j = 526 then 0x800019a2a0881509b51f71eb39d112a1981 else 0) else (if j < 528 then (if j = 527 then 0x800018aa6d8c174a6130742939f512a7d77 else 0) else (if j = 528 then 0x8000194e7a7cd6d9e55e732a599528a0d83 else 0))))) else (if j < 543 then (if j < 533 then (if j < 530 then (if j = 529 then 0x800018a6718c99b9d925762969e513a2584 else 0) else (if j = 530 then 0x8000181e4c8c5a09ad7176a829d52da1d82 else 0)) else (if j < 538 then (if j = 533 then 0x80001532756c62f9d9e9689c9985a49ce2b else 0) else (if j < 541 then (if j = 538 then 0x800018c5c15723e95a1e86d6b79a0d9f60f else 0) else (if j = 541 then 0x800018717f5fa4e9763b8417b7b5f59fa19 else 0)))) else (if j < 556 then (if j < 554 then (if j = 543 then 0x800017060c5e6489ce006b596941c6a2a29 else 0) else (if j = 554 then 0x8000189e265422f9c9c18a1607362ea2df8 else 0)) else (if j < 559 then (if j = 556 then 0x8000181dd95326b9ddf08616b75e26a1600 else 0) else (if j < 560 then (if j = 559 then 0x80001741f46025d9b5f082d7876220a0e08 else 0) else (if j = 560 then 0x800017e24452e52a219d87d666fa43a3df2 else 0)))))) else (if j < 603 then (if j < 593 then (if j < 585 then (if j < 575 then (if j = 561 then 0x80001851e85ba419cde18717074e19a3201 else 0) else (if j = 575 then 0x803ff7197c88948c8e2eb952994e49591f9 else 0)) else (if j < 589 then (if j = 585 then 0x800a053a729b0f5ffcdb71e629a96aa1596 else 0) else (if j < 592 then (if j = 589 then 0x8001e5a272a68d2ffcb468a7ca654aac968 else 0) else (if j = 592 then 0x800255765da54f0ffcbc6d6819e550a6981 else 0)))) else (if j < 600 then (if j < 599 then (if j = 593 then 0x800b26524c9a4ceffce475e659455f9b1bd else 0) else (if j = 599 then 0x800019fa7a8612fa1142712a59b519a5d7e else 0)) else (if j < 601 then (if j = 600 then 0x800018f68194d4d9cd3372697a2112a5578 else 0) else (if j < 602 then (if j = 601 then 0x800019a24a8358399d5a7569798924a158d else 0) else (if j = 602 then 0x800019ca7683d369797a716a399d30a1181 else 0))))) else (if j < 658 then (if j < 605 then (if j < 604 then (if j = 603 then 0x80001932278358897d9b762849753ea058c else 0) else (if j = 604 then 0x80001ae25a845209556e71ea496929a198c else 0)) else (if j < 606 then (if j = 605 then 0x800018f63d8c5a48f973776859ad2e9e98f else 0) else (if j < 637 then (if j = 606 then 0x8000198a379357394158762869d51ea3188 else 0) else (if j = 637 then 0x80377781ade91405663941258ffd2475dae else 0)))) else (if j < 671 then (if j < 670 then (if j = 658 then 0x803e35213e914a6ffe8bb0d5d81e994be1d else 0) else (if j = 670 then 0x803ff45e25a15eb3bb64c69aa95a239107e else 0)) else (if j < 707 then (if j = 671 then 0x803ff2b5fa96e5755752cb593995fd99c7c else 0) else (if j < 778 then (if j = 707 then 0x8037c691a0ead445427c43259ffd2e745a1 else 0) else (if j = 778 then 0x8036fe89a868d854866dffdd781d4e6b12d else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 448 oHint uHint (448+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 448 oHint uHint (448+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 448 oHint uHint (448+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 448 oHint uHint (448+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 448 oHint uHint (448+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 448 oHint uHint (448+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 448 oHint uHint (448+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 448 oHint uHint (448+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 448 oHint uHint (448+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 448 oHint uHint (448+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 448 oHint uHint (448+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 448 oHint uHint (448+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 448 oHint uHint (448+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 448 oHint uHint (448+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 448 oHint uHint (448+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 448 oHint uHint (448+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 448 oHint uHint (448+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 448 oHint uHint (448+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 448 oHint uHint (448+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 448 oHint uHint (448+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 448 oHint uHint (448+k)) 320 15 := by
  decide +kernel


theorem checked : Rows 448 449 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320)))))

end Row448

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
