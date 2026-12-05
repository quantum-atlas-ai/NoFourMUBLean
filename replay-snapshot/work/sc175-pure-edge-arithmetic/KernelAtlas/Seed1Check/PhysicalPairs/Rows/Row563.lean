import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row563

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 675 then (if j < 671 then (if j < 658 then (if j = 576 then 0x803ffa15c07c97560acb6c9d353653cf19f else 0) else (if j < 670 then (if j = 658 then 0x803ff7bd3773985a96dc7421152658c2574 else 0) else (if j = 670 then 0x8039c739ac745a544bff770be65e277afc1 else 0))) else (if j < 673 then (if j < 672 then (if j = 671 then 0x803ce5f1a05b63950bff79c8865e207cfeb else 0) else (if j = 672 then 0x800015db8e4d6428217b636c57da1983992 else 0)) else (if j < 674 then (if j = 673 then 0x800017b3b43e6896e9275e6e181a207f183 else 0) else (if j = 674 then 0x800015b7b05be4c74955602e181e187f983 else 0)))) else (if j < 678 then (if j < 676 then (if j = 675 then 0x8000160f496566a7e53d5e6b27fa2f84997 else 0) else (if j < 677 then (if j = 676 then 0x800014df4c67e238859561ea780e2186596 else 0) else (if j = 677 then 0x80001663805124979d735f6cb8421f81186 else 0))) else (if j < 681 then (if j < 679 then (if j = 678 then 0x800018eb543aa9f6f5325babe8423181d8b else 0) else (if j = 679 then 0x800016c71f59a65809635d6a181a3486198 else 0)) else (if j < 682 then (if j = 681 then 0x8000169b346966c735495b2b685a338258c else 0) else (if j = 682 then 0x80001526fd7ca4b849695da9282e368759b else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 563 oHint uHint (563+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 563 oHint uHint (563+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 563 oHint uHint (563+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 563 oHint uHint (563+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 563 oHint uHint (563+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 563 oHint uHint (563+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 563 oHint uHint (563+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 563 oHint uHint (563+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 563 oHint uHint (563+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 563 oHint uHint (563+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 563 oHint uHint (563+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 563 oHint uHint (563+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 563 oHint uHint (563+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 563 oHint uHint (563+k)) 208 12 := by
  decide +kernel


theorem checked : Rows 563 564 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment pass112 (append_segment pass128 pass144)) (append_segment (append_segment pass160 pass176) (append_segment pass192 pass208))))

end Row563

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
