import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row569

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 721 then (if j < 658 then (if j = 576 then 0x803ffa51b37658a626c873291599c0c855b else 0) else (if j < 714 then (if j = 658 then 0x803ff8112471584a5af17867a5720abc14d else 0) else (if j = 714 then 0x80001d563d352cc5ed5f5eb00881f47f571 else 0))) else (if j < 764 then (if j = 721 then 0x80001ce94c7e6995818e5ceea84a0d82178 else 0) else (if j < 765 then (if j = 764 then 0x802ebdaeff005c77220ba0a865313a91625 else 0) else (if j = 765 then 0x802c5e12d9005fe6a1fd9ee6b5c94e8d21d else 0))))

private theorem pass000 :
    segment (fun k => checkPair 569 oHint uHint (569+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 569 oHint uHint (569+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 569 oHint uHint (569+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 569 oHint uHint (569+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 569 oHint uHint (569+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 569 oHint uHint (569+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 569 oHint uHint (569+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 569 oHint uHint (569+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 569 oHint uHint (569+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 569 oHint uHint (569+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 569 oHint uHint (569+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 569 oHint uHint (569+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 569 oHint uHint (569+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 569 oHint uHint (569+k)) 208 6 := by
  decide +kernel


theorem checked : Rows 569 570 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment pass112 (append_segment pass128 pass144)) (append_segment (append_segment pass160 pass176) (append_segment pass192 pass208))))

end Row569

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
