import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row577

private def oHint (j : Nat) : Nat := (if j = 634 then 0x8432351d29e86a770d8a88a775dcce487ff else 0)

private def uHint (j : Nat) : Nat := (if j < 685 then (if j < 675 then (if j < 663 then (if j < 606 then (if j = 601 then 0x80001826188b99c9a1b4782408c570a59a8 else 0) else (if j < 662 then (if j = 606 then 0x800017fe199a97e92dbb7564290170a41a9 else 0) else (if j = 662 then 0x800019c16d9251982ab79e56685d5d9c240 else 0))) else (if j < 672 then (if j = 663 then 0x800018f1658b11d82f0b9b16282949a6646 else 0) else (if j < 673 then (if j = 672 then 0x80001163b0715c1a75c165a4e7e708509db else 0) else (if j = 673 then 0x800012d38270dfa9d989666497c31654dc7 else 0)))) else (if j < 681 then (if j < 677 then (if j = 675 then 0x800011673b971f4a31806364f7df29561b0 else 0) else (if j < 679 then (if j = 677 then 0x8000128b3b855c69e9bf67a397f2f9545e6 else 0) else (if j = 679 then 0x800012e2f18d1f19f9a76763b7cb0e5a1c4 else 0))) else (if j < 682 then (if j = 681 then 0x8000130ea4a99f1959a266a3a7db1259dc2 else 0) else (if j < 683 then (if j = 682 then 0x80001146d0b39e8a119663a4180b2057db5 else 0) else (if j = 683 then 0x800011d6d0b21bf99dbd6563881f05551d8 else 0))))) else (if j < 753 then (if j < 741 then (if j < 686 then (if j = 685 then 0x8000134e57af9e5995c46862e7ef025b1cd else 0) else (if j < 687 then (if j = 686 then 0x8000136de7d1a0b909a265e357eb245c9ab else 0) else (if j = 687 then 0x800011ee54c95e59a5b16523382f16585bd else 0))) else (if j < 743 then (if j = 741 then 0x800019e234946624598aa025c8cdf760578 else 0) else (if j < 744 then (if j = 743 then 0x80001a4a5395a564814fa52618c1fe5ad70 else 0) else (if j = 744 then 0x80001a7a34896583a1c8a2a608b20d5d965 else 0)))) else (if j < 766 then (if j < 757 then (if j = 753 then 0x80001956748ee5e61919a0e5a8c5fc5c584 else 0) else (if j < 761 then (if j = 757 then 0x8000198e799423b54d45a0e678d1fb5c575 else 0) else (if j = 761 then 0x8000195ead8e24d654e4a266a8c1ff58d7b else 0))) else (if j < 777 then (if j = 766 then 0x803ff85e4f0fc86ee3217fa3139047ec6ef else 0) else (if j < 778 then (if j = 777 then 0x80001846857a633599ed969a86eb7933a00 else 0) else (if j = 778 then 0x803ff8564b12ca2dab4e8163137c3cf3ed9 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 577 oHint uHint (577+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 577 oHint uHint (577+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 577 oHint uHint (577+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 577 oHint uHint (577+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 577 oHint uHint (577+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 577 oHint uHint (577+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 577 oHint uHint (577+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 577 oHint uHint (577+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 577 oHint uHint (577+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 577 oHint uHint (577+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 577 oHint uHint (577+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 577 oHint uHint (577+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 577 oHint uHint (577+k)) 192 14 := by
  decide +kernel


theorem checked : Rows 577 578 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192))))

end Row577

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
