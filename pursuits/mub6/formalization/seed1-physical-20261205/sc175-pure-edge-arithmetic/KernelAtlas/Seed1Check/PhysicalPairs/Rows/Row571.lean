import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row571

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 684 then (if j < 678 then (if j < 658 then (if j = 576 then 0x803ffa45c576d5c67ed05e6287223ec394b else 0) else (if j = 658 then 0x803ff8093671d61aa2f26d24763647bbd41 else 0)) else (if j < 680 then (if j = 678 then 0x800018e78f3369e6a9285a307906187655c else 0) else (if j = 680 then 0x800017bf374de5d7397b5b2eb91e1a78d64 else 0))) else (if j < 714 then (if j < 713 then (if j = 684 then 0x80001a32be4229a6d167586cf9122d7b56f else 0) else (if j = 713 then 0x800018fea369a7d6357456ed39422e79d6a else 0)) else (if j < 716 then (if j = 714 then 0x80001d061740eca5f969572c0906337bd7d else 0) else (if j < 721 then (if j = 716 then 0x8000176a8d782577b977572b3902318017f else 0) else (if j = 721 then 0x80001c715680a9b59d8e56ab88c23f7dd84 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 571 oHint uHint (571+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 571 oHint uHint (571+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 571 oHint uHint (571+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 571 oHint uHint (571+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 571 oHint uHint (571+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 571 oHint uHint (571+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 571 oHint uHint (571+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 571 oHint uHint (571+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 571 oHint uHint (571+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 571 oHint uHint (571+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 571 oHint uHint (571+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 571 oHint uHint (571+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 571 oHint uHint (571+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 571 oHint uHint (571+k)) 208 4 := by
  decide +kernel


theorem checked : Rows 571 572 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment pass112 (append_segment pass128 pass144)) (append_segment (append_segment pass160 pass176) (append_segment pass192 pass208))))

end Row571

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
