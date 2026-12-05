import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row602

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 756 then (if j < 658 then (if j < 614 then (if j < 612 then (if j = 610 then 0x803ff5e9049d75473ded4db47accb8a7979 else 0) else (if j < 613 then (if j = 612 then 0x803ff658d58c74b881fb5135ba54b6a0195 else 0) else (if j = 613 then 0x803ff67532acef26edd155347a6cc4a317d else 0))) else (if j < 617 then (if j < 615 then (if j = 614 then 0x803ff79d1ba46dd7d99a4af4da84c9a957b else 0) else (if j = 615 then 0x803ff7b521a6b386b5744d73bab4b4ae17a else 0)) else (if j < 618 then (if j = 617 then 0x803ff748708b7dc80db845b4bab8b9afd74 else 0) else (if j = 618 then 0x803ff6ccb7b5abf7fa0442f5fa5cf3ac159 else 0)))) else (if j < 711 then (if j < 670 then (if j = 658 then 0x800016a9db9450eb464871a5798d4c9b1d1 else 0) else (if j < 671 then (if j = 670 then 0x803ff815be69d42677b6386317ce9358b00 else 0) else (if j = 671 then 0x803ff745e353dd374b573ce4e8567955ad8 else 0))) else (if j < 724 then (if j < 712 then (if j = 711 then 0x80001470fba5e6d98a7f685ba8bd929b682 else 0) else (if j = 712 then 0x80001210b7cbe91a167c659d38c171a1e83 else 0)) else (if j < 726 then (if j = 724 then 0x80001d14ef986544e1deee546869a548e21 else 0) else (if j = 726 then 0x80001bfcf394262601dae5153855b54ae27 else 0))))) else (if j < 770 then (if j < 763 then (if j < 758 then (if j = 756 then 0x800017b58595271749f9a5d3d8ae3d52e74 else 0) else (if j < 760 then (if j = 758 then 0x8000196ce9a727041aa9a71269864a44686 else 0) else (if j = 760 then 0x800017b5819329d95557b09298563952e73 else 0))) else (if j < 768 then (if j < 765 then (if j = 763 then 0x800016d9ca626619264d6e59c8c5b195676 else 0) else (if j = 765 then 0x80001a5e66096908364376d708e1cd8d67a else 0)) else (if j < 769 then (if j = 768 then 0x8000140d7d96257a02506a5b78b9909ca77 else 0) else (if j = 769 then 0x8000167d388264693e896a1a08c1a997287 else 0)))) else (if j < 773 then (if j < 771 then (if j = 770 then 0x8000147d32a023a9ea7b685b38bd8b9d686 else 0) else (if j < 772 then (if j = 771 then 0x800012694fab26ba227869db88b1809da8a else 0) else (if j = 772 then 0x800014fdda6925a9f2706d5928ada698a88 else 0))) else (if j < 775 then (if j < 774 then (if j = 773 then 0x800013b1b38f230a6e5c6adaa8b18c9de81 else 0) else (if j = 774 then 0x800011cd75afe54ab259675c28b976a2e7d else 0)) else (if j < 776 then (if j = 775 then 0x800014cd888b66293a676d1ad8c19997280 else 0) else (if j = 776 then 0x800015d9b778e2b996626c59d8c5a897e7c else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 602 oHint uHint (602+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 602 oHint uHint (602+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 602 oHint uHint (602+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 602 oHint uHint (602+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 602 oHint uHint (602+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 602 oHint uHint (602+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 602 oHint uHint (602+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 602 oHint uHint (602+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 602 oHint uHint (602+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 602 oHint uHint (602+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 602 oHint uHint (602+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 602 oHint uHint (602+k)) 176 5 := by
  decide +kernel


theorem checked : Rows 602 603 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176))))

end Row602

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
